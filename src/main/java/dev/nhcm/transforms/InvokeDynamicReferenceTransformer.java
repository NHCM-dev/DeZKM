package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ValueResolver;
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.Handle;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.ConstantDynamic;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.MultiANewArrayInsnNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.io.IOException;
import java.io.InputStream;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

public final class InvokeDynamicReferenceTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-invokedynamic";
    }

    @Override
    public int transform(TransformContext context) {
        if (!context.options().analyzeInvokeDynamic) {
            return 0;
        }
        ValueResolver.clearAnalysisCache();

        int totalIndy = 0;
        int zkmReferences = 0;
        int nonConstantKeys = 0;
        int noTable = 0;
        int unresolved = 0;
        int incompatibleTypes = 0;
        int changes = 0;
        Map<String, Integer> remainingByHelper = new HashMap<>();
        java.util.List<String> debugExamples = new java.util.ArrayList<>();

        Map<String, ReferenceTable> tables = new HashMap<>();
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            ReferenceTable table = ReferenceTable.extract(jarClass);
            if (table != null) {
                tables.put(jarClass.node().name, table);
            }
        }
        if (context.options().verbose && !tables.isEmpty()) {
            int objects = 0;
            int strings = 0;
            for (ReferenceTable table : tables.values()) {
                objects += table.filledObjects();
                strings += table.filledStrings();
            }
            context.note("Detected " + tables.size() + " ZKM invokedynamic reference tables (object entries "
                    + objects + ", class/string entries " + strings + ").");
        }

        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof InvokeDynamicInsnNode indy)) {
                        continue;
                    }
                    totalIndy++;
                    if (!isZkmReferenceBootstrap(indy.bsm)) {
                        continue;
                    }
                    zkmReferences++;
                    ReferenceTable table = tables.get(indy.bsm.getOwner());
                    if (table == null) {
                        remainingByHelper.merge(indy.bsm.getOwner(), 1, Integer::sum);
                        if (context.options().verbose && debugExamples.size() < 5) {
                            debugExamples.add("no-table " + jarClass.node().name + "." + method.name + method.desc
                                    + " indy " + printableName(indy.name) + indy.desc
                                    + " bootstrap=" + indy.bsm.getOwner());
                        }
                        noTable++;
                        unresolved++;
                        continue;
                    }

                    KeyPair keys = collectTrailingLongKeys(context, method, indy);
                    if (keys == null) {
                        nonConstantKeys++;
                        remainingByHelper.merge(indy.bsm.getOwner(), 1, Integer::sum);
                        if (context.options().debug && debugExamples.size() < 5) {
                            debugExamples.add("dynamic-key " + jarClass.node().name + "."
                                    + method.name + method.desc + " indy " + printableName(indy.name)
                                    + indy.desc + " " + describeTrailingLongKeys(context, method, indy));
                        }
                        continue;
                    }

                    MemberRef member = table.resolve(indy.name, indy.desc, keys.first(), keys.second());
                    if (member == null) {
                        if (context.options().verbose && debugExamples.size() < 5) {
                            debugExamples.add(jarClass.node().name + "." + method.name + method.desc
                                    + " indy " + printableName(indy.name) + indy.desc
                                    + " keys=(" + keys.first() + "," + keys.second() + ") " + table.debug(keys.first(), keys.second()));
                        }
                        unresolved++;
                        remainingByHelper.merge(indy.bsm.getOwner(), 1, Integer::sum);
                        continue;
                    }
                    RewriteOutcome outcome = replaceInvokeDynamic(context, method, indy, keys, member);
                    if (outcome == RewriteOutcome.REPLACED) {
                        changes++;
                    } else {
                        if (outcome == RewriteOutcome.INCOMPATIBLE_TYPES) {
                            incompatibleTypes++;
                        }
                        unresolved++;
                        remainingByHelper.merge(indy.bsm.getOwner(), 1, Integer::sum);
                    }
                }
            }
        }

        if (zkmReferences > changes) {
            context.note("ZKM invokedynamic references: replaced " + changes + "/" + zkmReferences
                    + " callsites (total indy " + totalIndy + ", dynamic-key " + nonConstantKeys
                    + ", no-table " + noTable + ", type-incompatible " + incompatibleTypes
                    + ", unresolved " + unresolved + "). Dynamic-key sites usually come from methodParameterChanges=random.");
        }
        if (context.options().verbose && !debugExamples.isEmpty()) {
            context.note("First unresolved invokedynamic examples: " + String.join(" | ", debugExamples));
        }
        int removedHelpers = removeResolvedHelpers(context, tables, remainingByHelper);
        if (removedHelpers > 0) {
            context.note("Removed " + removedHelpers + " unreferenced ZKM invokedynamic helper classes.");
        }
        return changes + removedHelpers;
    }

    private static String describeTrailingLongKeys(TransformContext context,
                                                   MethodNode method,
                                                   InvokeDynamicInsnNode indy) {
        AbstractInsnNode secondEnd = AsmHelper.previousReal(indy);
        ValueResolver.Producer second = ValueResolver.readProducer(
                context, method, secondEnd, Type.LONG_TYPE, 0);
        if (second == null) {
            return "second=unreadable(opcode=" + opcodeOf(secondEnd) + ")";
        }
        if (!second.known()) {
            return "second=unknown(opcode=" + opcodeOf(secondEnd) + ")";
        }
        AbstractInsnNode firstEnd = AsmHelper.previousReal(second.firstInsn());
        ValueResolver.Producer first = ValueResolver.readProducer(
                context, method, firstEnd, Type.LONG_TYPE, 0);
        if (first == null) {
            return "second=" + second.value() + ", first=unreadable(opcode=" + opcodeOf(firstEnd) + ")";
        }
        return "second=" + second.value() + ", first="
                + (first.known() ? first.value() : "unknown")
                + "(opcode=" + opcodeOf(firstEnd) + ")";
    }

    private static int opcodeOf(AbstractInsnNode insn) {
        return insn == null ? -1 : insn.getOpcode();
    }

    private static int removeResolvedHelpers(TransformContext context,
                                             Map<String, ReferenceTable> tables,
                                             Map<String, Integer> remainingByHelper) {
        List<String> removable = new java.util.ArrayList<>();
        for (String helper : tables.keySet()) {
            JarClass helperClass = context.classMap().get(helper);
            if (helperClass == null
                    || context.isClassExcluded(helperClass)
                    || remainingByHelper.getOrDefault(helper, 0) != 0
                    || isReferencedOutside(context, helper)) {
                continue;
            }
            removable.add(helper);
        }
        removable.forEach(context.classMap()::remove);
        return removable.size();
    }

    private static boolean isReferencedOutside(TransformContext context, String helper) {
        for (JarClass jarClass : context.classes()) {
            ClassNode owner = jarClass.node();
            if (owner.name.equals(helper)) {
                continue;
            }
            if (helper.equals(owner.superName)
                    || owner.interfaces.contains(helper)
                    || helper.equals(owner.outerClass)
                    || helper.equals(owner.nestHostClass)
                    || owner.nestMembers != null && owner.nestMembers.contains(helper)
                    || owner.permittedSubclasses != null && owner.permittedSubclasses.contains(helper)) {
                return true;
            }
            for (org.objectweb.asm.tree.FieldNode field : owner.fields) {
                if (mentions(field.desc, helper) || mentions(field.signature, helper)) {
                    return true;
                }
            }
            for (MethodNode method : owner.methods) {
                if (mentions(method.desc, helper)
                        || mentions(method.signature, helper)
                        || method.exceptions != null && method.exceptions.contains(helper)) {
                    return true;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (insn instanceof FieldInsnNode field
                            && (field.owner.equals(helper) || mentions(field.desc, helper))) {
                        return true;
                    }
                    if (insn instanceof MethodInsnNode call
                            && (call.owner.equals(helper) || mentions(call.desc, helper))) {
                        return true;
                    }
                    if (insn instanceof TypeInsnNode type && mentions(type.desc, helper)) {
                        return true;
                    }
                    if (insn instanceof MultiANewArrayInsnNode multi && mentions(multi.desc, helper)) {
                        return true;
                    }
                    if (insn instanceof InvokeDynamicInsnNode indy) {
                        if (handleMentions(indy.bsm, helper) || mentions(indy.desc, helper)) {
                            return true;
                        }
                        for (Object arg : indy.bsmArgs) {
                            if (constantMentions(arg, helper)) {
                                return true;
                            }
                        }
                    }
                    if (insn instanceof LdcInsnNode ldc && constantMentions(ldc.cst, helper)) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    private static boolean constantMentions(Object value, String helper) {
        if (value instanceof Handle handle) {
            return handleMentions(handle, helper);
        }
        if (value instanceof Type type) {
            return mentions(type.getDescriptor(), helper);
        }
        if (value instanceof ConstantDynamic dynamic) {
            if (mentions(dynamic.getDescriptor(), helper)
                    || handleMentions(dynamic.getBootstrapMethod(), helper)) {
                return true;
            }
            for (int i = 0; i < dynamic.getBootstrapMethodArgumentCount(); i++) {
                if (constantMentions(dynamic.getBootstrapMethodArgument(i), helper)) {
                    return true;
                }
            }
        }
        return false;
    }

    private static boolean handleMentions(Handle handle, String helper) {
        return handle.getOwner().equals(helper) || mentions(handle.getDesc(), helper);
    }

    private static boolean mentions(String value, String helper) {
        return value != null && (value.equals(helper) || value.contains("L" + helper + ";"));
    }

    private static String printableName(String name) {
        if (name == null || name.isEmpty()) {
            return "";
        }
        char first = name.charAt(0);
        if (Character.isISOControl(first) || first > 127) {
            return "\\u" + String.format("%04x", (int) first);
        }
        return name;
    }

    private static RewriteOutcome replaceInvokeDynamic(TransformContext context,
                                                        MethodNode method,
                                                        InvokeDynamicInsnNode indy,
                                                        KeyPair keys,
                                                        MemberRef member) {
        InsnList replacement = new InsnList();
        // The two ZKM keys are the trailing stack arguments. Consume their values
        // at the callsite instead of deleting producer instructions: a producer
        // may trigger class initialization or contain another observable effect.
        replacement.add(new InsnNode(POP2));
        replacement.add(new InsnNode(POP2));
        CallSiteAdaptation adaptation;
        if (member instanceof MethodRef methodRef) {
            if (methodRef.name.startsWith("<")) {
                return RewriteOutcome.INCOMPATIBLE_TYPES;
            }
            if (context.isMethodExcluded(methodRef.owner, methodRef.name, methodRef.desc)) {
                return RewriteOutcome.EXCLUDED;
            }
            Optional<Boolean> ownerInterface = interfaceStatus(context, methodRef.owner);
            if (ownerInterface.isEmpty()) {
                return RewriteOutcome.UNKNOWN_OWNER_KIND;
            }
            int opcode = switch (methodRef.kind) {
                case STATIC -> INVOKESTATIC;
                case VIRTUAL -> ownerInterface.get() ? INVOKEINTERFACE : INVOKEVIRTUAL;
                case SPECIAL -> INVOKESPECIAL;
            };
            adaptation = adaptationForMethod(indy.desc, methodRef);
            if (!adaptation.compatible) {
                return RewriteOutcome.INCOMPATIBLE_TYPES;
            }
            appendArgumentAdaptation(method, replacement, adaptation);
            replacement.add(new MethodInsnNode(opcode, methodRef.owner, methodRef.name,
                    methodRef.desc, ownerInterface.get()));
        } else if (member instanceof FieldRef fieldRef) {
            if (context.isFieldExcluded(fieldRef.owner, fieldRef.name, fieldRef.desc)) {
                return RewriteOutcome.EXCLUDED;
            }
            adaptation = adaptationForField(indy.desc, fieldRef);
            if (!adaptation.compatible) {
                return RewriteOutcome.INCOMPATIBLE_TYPES;
            }
            appendArgumentAdaptation(method, replacement, adaptation);
            replacement.add(new FieldInsnNode(fieldRef.kind.opcode, fieldRef.owner, fieldRef.name, fieldRef.desc));
        } else {
            return RewriteOutcome.INCOMPATIBLE_TYPES;
        }
        if (adaptation.returnCast != null) {
            replacement.add(checkcast(adaptation.returnCast));
        }

        method.instructions.insertBefore(indy, replacement);
        method.instructions.remove(indy);
        ValueResolver.invalidateAnalysis(method);
        return RewriteOutcome.REPLACED;
    }

    private static CallSiteAdaptation adaptationForMethod(String indyDesc, MethodRef method) {
        String callSite = stripTrailingKeys(indyDesc);
        Type target = Type.getMethodType(method.desc);
        Type[] declared = target.getArgumentTypes();
        Type[] arguments;
        if (method.kind == MethodKind.STATIC) {
            arguments = declared;
        } else {
            arguments = new Type[declared.length + 1];
            arguments[0] = Type.getObjectType(method.owner);
            System.arraycopy(declared, 0, arguments, 1, declared.length);
        }
        return CallSiteAdaptation.between(callSite,
                Type.getMethodDescriptor(target.getReturnType(), arguments));
    }

    private static CallSiteAdaptation adaptationForField(String indyDesc, FieldRef field) {
        Type owner = Type.getObjectType(field.owner);
        Type fieldType = Type.getType(field.desc);
        String target = switch (field.kind) {
            case GET_INSTANCE -> Type.getMethodDescriptor(fieldType, owner);
            case PUT_INSTANCE -> Type.getMethodDescriptor(Type.VOID_TYPE, owner, fieldType);
            case GET_STATIC -> Type.getMethodDescriptor(fieldType);
            case PUT_STATIC -> Type.getMethodDescriptor(Type.VOID_TYPE, fieldType);
        };
        return CallSiteAdaptation.between(stripTrailingKeys(indyDesc), target);
    }

    private static String stripTrailingKeys(String descriptor) {
        Type method = Type.getMethodType(descriptor);
        Type[] arguments = method.getArgumentTypes();
        if (arguments.length < 2
                || arguments[arguments.length - 2].getSort() != Type.LONG
                || arguments[arguments.length - 1].getSort() != Type.LONG) {
            throw new IllegalArgumentException("descriptor does not end in two long keys: " + descriptor);
        }
        return Type.getMethodDescriptor(method.getReturnType(),
                Arrays.copyOf(arguments, arguments.length - 2));
    }

    private static void appendArgumentAdaptation(MethodNode method,
                                                 InsnList replacement,
                                                 CallSiteAdaptation adaptation) {
        if (!adaptation.hasArgumentCasts()) {
            return;
        }
        ensureMaxLocals(method);
        int[] locals = new int[adaptation.sourceArguments.length];
        for (int index = adaptation.sourceArguments.length - 1; index >= 0; index--) {
            Type source = adaptation.sourceArguments[index];
            locals[index] = method.maxLocals;
            method.maxLocals += source.getSize();
            replacement.add(new VarInsnNode(source.getOpcode(ISTORE), locals[index]));
        }
        for (int index = 0; index < adaptation.sourceArguments.length; index++) {
            Type source = adaptation.sourceArguments[index];
            replacement.add(new VarInsnNode(source.getOpcode(ILOAD), locals[index]));
            Type cast = adaptation.argumentCasts[index];
            if (cast != null) {
                replacement.add(checkcast(cast));
            }
        }
    }

    private static TypeInsnNode checkcast(Type type) {
        return new TypeInsnNode(CHECKCAST,
                type.getSort() == Type.ARRAY ? type.getDescriptor() : type.getInternalName());
    }

    private static void ensureMaxLocals(MethodNode method) {
        int required = (method.access & ACC_STATIC) == 0 ? 1 : 0;
        for (Type argument : Type.getArgumentTypes(method.desc)) {
            required += argument.getSize();
        }
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof VarInsnNode variable) {
                int size = variable.getOpcode() == LLOAD || variable.getOpcode() == DLOAD
                        || variable.getOpcode() == LSTORE || variable.getOpcode() == DSTORE ? 2 : 1;
                required = Math.max(required, variable.var + size);
            }
        }
        method.maxLocals = Math.max(method.maxLocals, required);
    }

    static boolean rewriteMethodForTest(MethodNode method,
                                        InvokeDynamicInsnNode indy,
                                        String owner,
                                        String name,
                                        String descriptor,
                                        int opcode,
                                        boolean isInterface) {
        if (name.startsWith("<")) {
            return false;
        }
        MethodKind kind = switch (opcode) {
            case INVOKESTATIC -> MethodKind.STATIC;
            case INVOKEVIRTUAL, INVOKEINTERFACE -> MethodKind.VIRTUAL;
            case INVOKESPECIAL -> MethodKind.SPECIAL;
            default -> throw new IllegalArgumentException("unsupported opcode " + opcode);
        };
        MethodRef target = new MethodRef(owner, name, descriptor, kind);
        CallSiteAdaptation adaptation = adaptationForMethod(indy.desc, target);
        if (!adaptation.compatible) {
            return false;
        }
        InsnList replacement = new InsnList();
        replacement.add(new InsnNode(POP2));
        replacement.add(new InsnNode(POP2));
        appendArgumentAdaptation(method, replacement, adaptation);
        replacement.add(new MethodInsnNode(opcode, owner, name, descriptor, isInterface));
        if (adaptation.returnCast != null) {
            replacement.add(checkcast(adaptation.returnCast));
        }
        method.instructions.insertBefore(indy, replacement);
        method.instructions.remove(indy);
        return true;
    }

    private enum RewriteOutcome {
        REPLACED,
        EXCLUDED,
        UNKNOWN_OWNER_KIND,
        INCOMPATIBLE_TYPES
    }

    private static final class CallSiteAdaptation {
        private final boolean compatible;
        private final Type[] sourceArguments;
        private final Type[] argumentCasts;
        private final Type returnCast;

        private CallSiteAdaptation(boolean compatible,
                                   Type[] sourceArguments,
                                   Type[] argumentCasts,
                                   Type returnCast) {
            this.compatible = compatible;
            this.sourceArguments = sourceArguments;
            this.argumentCasts = argumentCasts;
            this.returnCast = returnCast;
        }

        private static CallSiteAdaptation between(String callSiteDescriptor,
                                                  String targetDescriptor) {
            try {
                Type callSite = Type.getMethodType(callSiteDescriptor);
                Type target = Type.getMethodType(targetDescriptor);
                Type[] sources = callSite.getArgumentTypes();
                Type[] destinations = target.getArgumentTypes();
                if (sources.length != destinations.length) {
                    return incompatible(sources);
                }
                Type[] casts = new Type[sources.length];
                for (int index = 0; index < sources.length; index++) {
                    if (sources[index].equals(destinations[index])) {
                        continue;
                    }
                    if (!isReference(sources[index]) || !isReference(destinations[index])) {
                        return incompatible(sources);
                    }
                    casts[index] = destinations[index];
                }
                Type targetReturn = target.getReturnType();
                Type callSiteReturn = callSite.getReturnType();
                Type returnCast = null;
                if (!targetReturn.equals(callSiteReturn)) {
                    if (!isReference(targetReturn) || !isReference(callSiteReturn)) {
                        return incompatible(sources);
                    }
                    returnCast = callSiteReturn;
                }
                return new CallSiteAdaptation(true, sources, casts, returnCast);
            } catch (RuntimeException ignored) {
                return incompatible(new Type[0]);
            }
        }

        private static CallSiteAdaptation incompatible(Type[] sources) {
            return new CallSiteAdaptation(false, sources, new Type[sources.length], null);
        }

        private boolean hasArgumentCasts() {
            for (Type cast : argumentCasts) {
                if (cast != null) {
                    return true;
                }
            }
            return false;
        }

        private static boolean isReference(Type type) {
            return type.getSort() == Type.OBJECT || type.getSort() == Type.ARRAY;
        }
    }

    static Optional<Boolean> interfaceStatus(TransformContext context, String owner) {
        Optional<ClassNode> node = context.findClass(owner);
        if (node.isPresent()) {
            return Optional.of((node.get().access & ACC_INTERFACE) != 0);
        }
        if (owner.startsWith("[")) {
            return Optional.of(false);
        }
        String resource = owner + ".class";
        try (InputStream stream = ClassLoader.getSystemResourceAsStream(resource)) {
            if (stream == null) {
                return Optional.empty();
            }
            return Optional.of((new ClassReader(stream).getAccess() & ACC_INTERFACE) != 0);
        } catch (IOException | RuntimeException ignored) {
            return Optional.empty();
        }
    }

    private static boolean isZkmReferenceBootstrap(Handle bsm) {
        return bsm.getTag() == H_INVOKESTATIC
                && bsm.getDesc().equals("(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/String;Ljava/lang/invoke/MethodType;)Ljava/lang/invoke/CallSite;");
    }

    private static KeyPair collectTrailingLongKeys(TransformContext context, MethodNode method, InvokeDynamicInsnNode indy) {
        Type[] args = Type.getArgumentTypes(indy.desc);
        if (args.length < 2 || args[args.length - 1].getSort() != Type.LONG || args[args.length - 2].getSort() != Type.LONG) {
            return null;
        }
        LongProducer second = readLongProducer(context, method, AsmHelper.previousReal(indy));
        if (second == null) {
            return null;
        }
        LongProducer first = readLongProducer(context, method, AsmHelper.previousReal(second.firstInsn));
        if (first == null) {
            return null;
        }
        return new KeyPair(first, second);
    }

    private static LongProducer readLongProducer(TransformContext context, MethodNode method, AbstractInsnNode last) {
        ValueResolver.Producer producer = ValueResolver.readProducer(context, method, last, Type.LONG_TYPE, 0);
        if (producer == null || !producer.known() || !(producer.value() instanceof Number number)) {
            return null;
        }
        return new LongProducer(producer.firstInsn(), producer.lastInsn(), number.longValue());
    }

    private record LongProducer(AbstractInsnNode firstInsn, AbstractInsnNode lastInsn, long value) {
    }

    private record KeyPair(LongProducer firstProducer, LongProducer secondProducer) {
        long first() {
            return firstProducer.value;
        }

        long second() {
            return secondProducer.value;
        }
    }

    private sealed interface MemberRef permits MethodRef, FieldRef {
    }

    private record MethodRef(String owner, String name, String desc, MethodKind kind) implements MemberRef {
    }

    private record FieldRef(String owner, String name, String desc, FieldKind kind) implements MemberRef {
    }

    private enum MethodKind {
        STATIC,
        VIRTUAL,
        SPECIAL
    }

    private enum FieldKind {
        GET_INSTANCE(GETFIELD),
        PUT_INSTANCE(PUTFIELD),
        GET_STATIC(GETSTATIC),
        PUT_STATIC(PUTSTATIC);

        private final int opcode;

        FieldKind(int opcode) {
            this.opcode = opcode;
        }
    }

    private static final class ReferenceTable {
        private final String objectField;
        private final String stringField;
        private final Object[] objects;
        private final String[] strings;
        private final String[] primitiveDescriptors;
        private final int[] switchKeys;
        private final ReferenceKinds kinds;

        private ReferenceTable(String objectField,
                               String stringField,
                               Object[] objects,
                               String[] strings,
                               String[] primitiveDescriptors,
                               int[] switchKeys,
                               ReferenceKinds kinds) {
            this.objectField = objectField;
            this.stringField = stringField;
            this.objects = objects;
            this.strings = strings;
            this.primitiveDescriptors = primitiveDescriptors;
            this.switchKeys = switchKeys;
            this.kinds = kinds;
        }

        static ReferenceTable extract(JarClass jarClass) {
            ClinitLayout layout = detectLayout(jarClass);
            if (layout == null) {
                return null;
            }
            MethodNode tableMethod = findMethod(jarClass, layout.initMethod, "()V");
            MethodNode indexMethod = findIndexMethod(jarClass);
            if (tableMethod == null || indexMethod == null) {
                return null;
            }
            int[] switchKeys = extractSwitchKeys(indexMethod);
            ReferenceKinds kinds = ReferenceKinds.extract(jarClass);
            if (switchKeys == null || kinds == null) {
                return null;
            }

            Object[] objects = new Object[Math.max(layout.objectSize, layout.stringSize)];
            String[] strings = new String[Math.max(layout.objectSize, layout.stringSize)];
            String[] primitiveDescriptors = new String[Math.max(layout.objectSize, layout.stringSize)];

            List<AbstractInsnNode> insns = AsmHelper.realInstructions(tableMethod);
            readObjectStores(insns, objects, primitiveDescriptors);
            readStringStores(insns, layout.stringField, strings);

            return new ReferenceTable(layout.objectField, layout.stringField, objects, strings,
                    primitiveDescriptors, switchKeys, kinds);
        }

        MemberRef resolve(String indyName, String indyDesc, long key1, long key2) {
            int index = decodeIndex(key1, key2);
            if (index < 0 || index >= strings.length || strings[index] == null) {
                return null;
            }
            String[] parts = trimTrailingEmpty(strings[index].split(String.valueOf((char) 8), -1));
            if (parts.length < 3) {
                return null;
            }

            char kind = indyName.isEmpty() ? 0 : indyName.charAt(0);
            FieldKind fieldKind = kinds.fieldKind(kind);
            if (fieldKind != null) {
                if (parts.length != 3) {
                    return null;
                }
                String owner = classNameFromToken(parts[0], true);
                String desc = descriptorFromToken(parts[2]);
                if (owner == null || desc == null) {
                    return null;
                }
                return new FieldRef(owner, parts[1], desc, fieldKind);
            }

            MethodKind methodKind = kinds.methodKind(kind);
            if (methodKind == null) {
                return null;
            }
            String owner = classNameFromToken(parts[0], true);
            String returnDesc = descriptorFromToken(parts[parts.length - 1]);
            if (owner == null || returnDesc == null) {
                return null;
            }
            StringBuilder desc = new StringBuilder("(");
            for (int i = 2; i < parts.length - 1; i++) {
                String argDesc = descriptorFromToken(parts[i]);
                if (argDesc == null) {
                    return null;
                }
                desc.append(argDesc);
            }
            desc.append(')').append(returnDesc);
            return new MethodRef(owner, parts[1], desc.toString(), methodKind);
        }

        private static String[] trimTrailingEmpty(String[] parts) {
            int length = parts.length;
            while (length > 0 && parts[length - 1].isEmpty()) {
                length--;
            }
            return length == parts.length ? parts : Arrays.copyOf(parts, length);
        }

        private int decodeIndex(long key1, long key2) {
            long mixed = key1 ^ ((key2 << 48) | key2);
            int index = (int) (mixed >>> 46);
            if (index < 0 || index >= objects.length) {
                return -1;
            }
            if (strings[index] != null || !(objects[index] instanceof String encrypted)) {
                return index;
            }

            int keySelector = (int) ((mixed >>> 42) & 63L);
            int base = switchKeys[keySelector];
            int[] keys = new int[6];
            for (int i = 0; i < keys.length; i++) {
                int shift = 7 * (5 - i);
                int value = (int) ((mixed >>> shift) & 127L) - base;
                if (value < 0) {
                    value += 128;
                }
                keys[i] = value;
            }

            char[] chars = encrypted.toCharArray();
            for (int i = 0; i < chars.length; i++) {
                chars[i] = (char) (chars[i] ^ keys[i % keys.length]);
            }
            strings[index] = new String(chars);
            return index;
        }

        int filledObjects() {
            int count = 0;
            for (Object object : objects) {
                if (object != null) {
                    count++;
                }
            }
            return count;
        }

        int filledStrings() {
            int count = 0;
            for (String string : strings) {
                if (string != null) {
                    count++;
                }
            }
            return count;
        }

        String debug(long key1, long key2) {
            int index = decodeIndex(key1, key2);
            Object object = index >= 0 && index < objects.length ? objects[index] : null;
            String string = index >= 0 && index < strings.length ? strings[index] : null;
            return "idx=" + index
                    + ", object=" + (object == null ? "null" : object.getClass().getSimpleName())
                    + ", string=" + abbreviate(string);
        }

        private static String abbreviate(String value) {
            if (value == null) {
                return "null";
            }
            String escaped = value.replace("\n", "\\n").replace("\r", "\\r").replace(String.valueOf((char) 8), "\\b");
            return escaped.length() > 96 ? escaped.substring(0, 96) + "..." : escaped;
        }

        private String classNameFromToken(String token, boolean internalName) {
            int index = classIndexFromToken(token);
            if (index < 0 || index >= strings.length) {
                return null;
            }
            String desc = primitiveDescriptors[index];
            if (desc != null) {
                return primitiveOwner(desc);
            }
            String name = strings[index];
            if (name == null) {
                return null;
            }
            return internalName ? name.replace('.', '/') : name;
        }

        private String descriptorFromToken(String token) {
            int index = classIndexFromToken(token);
            if (index < 0 || index >= strings.length) {
                return null;
            }
            if (primitiveDescriptors[index] != null) {
                return primitiveDescriptors[index];
            }
            String name = strings[index];
            if (name == null) {
                return null;
            }
            if (name.startsWith("[")) {
                return name.replace('.', '/');
            }
            return "L" + name.replace('.', '/') + ";";
        }

        private int classIndexFromToken(String token) {
            try {
                return decodeIndex(Long.parseLong(token, 36), 0L);
            } catch (RuntimeException ignored) {
                return -1;
            }
        }

        private static String primitiveOwner(String desc) {
            return switch (desc) {
                case "Z" -> "java/lang/Boolean";
                case "B" -> "java/lang/Byte";
                case "C" -> "java/lang/Character";
                case "S" -> "java/lang/Short";
                case "I" -> "java/lang/Integer";
                case "F" -> "java/lang/Float";
                case "J" -> "java/lang/Long";
                case "D" -> "java/lang/Double";
                case "V" -> "java/lang/Void";
                default -> null;
            };
        }

        private static void readObjectStores(List<AbstractInsnNode> insns,
                                             Object[] objects,
                                             String[] primitiveDescriptors) {
            for (int i = 0; i + 3 < insns.size(); i++) {
                AbstractInsnNode first = insns.get(i);
                if (first.getOpcode() != DUP) {
                    continue;
                }
                Optional<Integer> index = AsmHelper.intValue(insns.get(i + 1));
                if (index.isEmpty() || index.get() < 0 || index.get() >= objects.length) {
                    continue;
                }
                AbstractInsnNode value = insns.get(i + 2);
                if (insns.get(i + 3).getOpcode() != AASTORE) {
                    continue;
                }
                if (value instanceof org.objectweb.asm.tree.LdcInsnNode ldc && ldc.cst instanceof String string) {
                    objects[index.get()] = string;
                } else if (value instanceof FieldInsnNode field
                        && field.getOpcode() == GETSTATIC
                        && field.name.equals("TYPE")
                        && field.desc.equals("Ljava/lang/Class;")) {
                    primitiveDescriptors[index.get()] = primitiveDesc(field.owner);
                    objects[index.get()] = Primitive.INSTANCE;
                }
            }
        }

        private static void readStringStores(List<AbstractInsnNode> insns, String stringField, String[] strings) {
            for (int i = 0; i + 3 < insns.size(); i++) {
                if (!(insns.get(i) instanceof FieldInsnNode field)
                        || field.getOpcode() != GETSTATIC
                        || !field.name.equals(stringField)
                        || !field.desc.equals("[Ljava/lang/String;")) {
                    continue;
                }
                Optional<Integer> index = AsmHelper.intValue(insns.get(i + 1));
                if (index.isEmpty() || index.get() < 0 || index.get() >= strings.length) {
                    continue;
                }
                AbstractInsnNode value = insns.get(i + 2);
                AbstractInsnNode store = insns.get(i + 3);
                if (value instanceof org.objectweb.asm.tree.LdcInsnNode ldc && ldc.cst instanceof String string && store.getOpcode() == AASTORE) {
                    strings[index.get()] = string;
                }
            }
        }

        private static String primitiveDesc(String owner) {
            return switch (owner) {
                case "java/lang/Boolean" -> "Z";
                case "java/lang/Byte" -> "B";
                case "java/lang/Character" -> "C";
                case "java/lang/Short" -> "S";
                case "java/lang/Integer" -> "I";
                case "java/lang/Float" -> "F";
                case "java/lang/Long" -> "J";
                case "java/lang/Double" -> "D";
                case "java/lang/Void" -> "V";
                default -> null;
            };
        }

        private static int[] extractSwitchKeys(MethodNode indexMethod) {
            for (AbstractInsnNode insn : indexMethod.instructions.toArray()) {
                if (!(insn instanceof TableSwitchInsnNode table) || table.min != 0 || table.labels.size() < 16) {
                    continue;
                }
                int[] keys = new int[64];
                Arrays.fill(keys, -1);
                boolean ok = true;
                for (int i = 0; i < table.labels.size() && i < 63; i++) {
                    Optional<Integer> value = AsmHelper.intValue(AsmHelper.nextReal(table.labels.get(i)));
                    if (value.isEmpty()) {
                        ok = false;
                        break;
                    }
                    keys[i] = value.get();
                }
                Optional<Integer> defaultValue = AsmHelper.intValue(AsmHelper.nextReal(table.dflt));
                if (ok && defaultValue.isPresent()) {
                    keys[63] = defaultValue.get();
                    return keys;
                }
            }
            return null;
        }

        private static MethodNode findIndexMethod(JarClass jarClass) {
            for (MethodNode method : jarClass.node().methods) {
                if ((method.access & ACC_STATIC) != 0 && method.desc.equals("(JJ)I")) {
                    return method;
                }
            }
            return null;
        }

        private static MethodNode findMethod(JarClass jarClass, String name, String desc) {
            for (MethodNode method : jarClass.node().methods) {
                if (method.name.equals(name) && method.desc.equals(desc)) {
                    return method;
                }
            }
            return null;
        }

        private static ClinitLayout detectLayout(JarClass jarClass) {
            MethodNode clinit = findMethod(jarClass, "<clinit>", "()V");
            if (clinit == null) {
                return null;
            }
            List<AbstractInsnNode> insns = AsmHelper.realInstructions(clinit);
            String objectField = null;
            String stringField = null;
            int objectSize = 0;
            int stringSize = 0;
            String initMethod = null;

            for (int i = 0; i + 2 < insns.size(); i++) {
                Optional<Integer> size = AsmHelper.intValue(insns.get(i));
                if (size.isEmpty() || !(insns.get(i + 2) instanceof FieldInsnNode put) || put.getOpcode() != PUTSTATIC) {
                    continue;
                }
                if (put.desc.equals("[Ljava/lang/Object;")) {
                    objectField = put.name;
                    objectSize = size.get();
                } else if (put.desc.equals("[Ljava/lang/String;")) {
                    stringField = put.name;
                    stringSize = size.get();
                }
            }

            if (objectField == null || stringField == null) {
                return null;
            }

            for (AbstractInsnNode insn : insns) {
                if (insn instanceof MethodInsnNode call
                        && call.getOpcode() == INVOKESTATIC
                        && call.owner.equals(jarClass.node().name)
                        && call.desc.equals("()V")) {
                    MethodNode candidate = findMethod(jarClass, call.name, call.desc);
                    if (candidate != null && fillsObjectField(candidate, objectField)) {
                        initMethod = call.name;
                        break;
                    }
                }
            }
            return initMethod == null ? null : new ClinitLayout(objectField, stringField, objectSize, stringSize, initMethod);
        }

        private static boolean fillsObjectField(MethodNode method, String objectField) {
            for (AbstractInsnNode insn : method.instructions.toArray()) {
                if (insn instanceof FieldInsnNode field && field.getOpcode() == GETSTATIC) {
                    if (field.name.equals(objectField) && field.desc.equals("[Ljava/lang/Object;")) {
                        return true;
                    }
                }
            }
            return false;
        }

        private enum Primitive {
            INSTANCE
        }

        private record ClinitLayout(String objectField, String stringField, int objectSize, int stringSize, String initMethod) {
        }
    }

    private static final class ReferenceKinds {
        private static final String LOOKUP = "java/lang/invoke/MethodHandles$Lookup";

        private final Map<Character, FieldKind> fields;
        private final Character virtualMethod;
        private final Character staticMethod;

        private ReferenceKinds(Map<Character, FieldKind> fields,
                               Character virtualMethod,
                               Character staticMethod) {
            this.fields = fields;
            this.virtualMethod = virtualMethod;
            this.staticMethod = staticMethod;
        }

        static ReferenceKinds extract(JarClass jarClass) {
            for (MethodNode method : jarClass.node().methods) {
                if (!containsLookupResolver(method)) {
                    continue;
                }

                Map<String, Character> guarded = new HashMap<>();
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (insn instanceof MethodInsnNode call
                            && call.owner.equals(LOOKUP)
                            && call.name.startsWith("find")) {
                        Character value = guardedCharacter(method, call);
                        if (value != null) {
                            guarded.put(call.name, value);
                        }
                    }
                }

                Set<Character> fieldCharacters = fieldCharacters(method);
                Character getter = guarded.get("findGetter");
                Character setter = guarded.get("findSetter");
                Character staticGetter = guarded.get("findStaticGetter");
                Character virtualMethod = guarded.get("findVirtual");
                Character staticMethod = guarded.get("findStatic");
                if (getter == null || setter == null || staticGetter == null
                        || virtualMethod == null || staticMethod == null || fieldCharacters.size() != 4) {
                    continue;
                }

                Set<Character> remaining = new HashSet<>(fieldCharacters);
                remaining.remove(getter);
                remaining.remove(setter);
                remaining.remove(staticGetter);
                if (remaining.size() != 1) {
                    continue;
                }

                Map<Character, FieldKind> fields = new HashMap<>();
                fields.put(getter, FieldKind.GET_INSTANCE);
                fields.put(setter, FieldKind.PUT_INSTANCE);
                fields.put(staticGetter, FieldKind.GET_STATIC);
                fields.put(remaining.iterator().next(), FieldKind.PUT_STATIC);
                return new ReferenceKinds(fields, virtualMethod, staticMethod);
            }
            return null;
        }

        FieldKind fieldKind(char value) {
            return fields.get(value);
        }

        MethodKind methodKind(char value) {
            if (virtualMethod != null && value == virtualMethod) {
                return MethodKind.VIRTUAL;
            }
            if (staticMethod != null && value == staticMethod) {
                return MethodKind.STATIC;
            }
            return fields.containsKey(value) ? null : MethodKind.SPECIAL;
        }

        private static boolean containsLookupResolver(MethodNode method) {
            boolean field = false;
            boolean methodCall = false;
            for (AbstractInsnNode insn : method.instructions.toArray()) {
                if (!(insn instanceof MethodInsnNode call) || !call.owner.equals(LOOKUP)) {
                    continue;
                }
                field |= call.name.equals("findGetter");
                methodCall |= call.name.equals("findVirtual");
            }
            return field && methodCall;
        }

        private static Character guardedCharacter(MethodNode method, MethodInsnNode lookupCall) {
            Map<AbstractInsnNode, Integer> indexes = instructionIndexes(method);
            int callIndex = indexes.getOrDefault(lookupCall, -1);
            int inspected = 0;
            for (AbstractInsnNode cursor = lookupCall.getPrevious();
                 cursor != null && inspected < 40;
                 cursor = cursor.getPrevious()) {
                if (cursor.getOpcode() >= 0) {
                    inspected++;
                }
                if (!(cursor instanceof JumpInsnNode jump) || jump.getOpcode() != IF_ICMPNE) {
                    continue;
                }
                int targetIndex = indexes.getOrDefault(jump.label, -1);
                if (targetIndex <= callIndex) {
                    continue;
                }
                Optional<Integer> value = AsmHelper.intValue(AsmHelper.previousReal(jump));
                if (value.isPresent() && value.get() >= Character.MIN_VALUE && value.get() <= Character.MAX_VALUE) {
                    return (char) value.get().intValue();
                }
            }
            return null;
        }

        private static Set<Character> fieldCharacters(MethodNode method) {
            Set<Character> result = new HashSet<>();
            AbstractInsnNode fieldResolver = null;
            for (AbstractInsnNode insn : method.instructions.toArray()) {
                if (insn instanceof MethodInsnNode call
                        && call.desc.equals("(JJ)Ljava/lang/reflect/Field;")) {
                    fieldResolver = call;
                    break;
                }
            }
            if (fieldResolver == null) {
                return result;
            }

            for (AbstractInsnNode insn = method.instructions.getFirst(); insn != fieldResolver; insn = insn.getNext()) {
                if (!(insn instanceof JumpInsnNode jump)
                        || (jump.getOpcode() != IF_ICMPEQ && jump.getOpcode() != IF_ICMPNE)) {
                    continue;
                }
                Optional<Integer> value = AsmHelper.intValue(AsmHelper.previousReal(jump));
                if (value.isPresent() && value.get() >= Character.MIN_VALUE && value.get() <= Character.MAX_VALUE) {
                    result.add((char) value.get().intValue());
                }
            }
            return result;
        }

        private static Map<AbstractInsnNode, Integer> instructionIndexes(MethodNode method) {
            Map<AbstractInsnNode, Integer> indexes = new HashMap<>();
            int index = 0;
            for (AbstractInsnNode insn = method.instructions.getFirst(); insn != null; insn = insn.getNext()) {
                indexes.put(insn, index++);
            }
            return indexes;
        }
    }
}
