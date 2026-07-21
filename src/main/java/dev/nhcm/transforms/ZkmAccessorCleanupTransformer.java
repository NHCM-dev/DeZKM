package dev.nhcm.transforms;

import dev.nhcm.analysis.ReferenceCounter;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.IntInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.HashMap;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Optional;

public final class ZkmAccessorCleanupTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-accessor-cleanup";
    }

    @Override
    public int transform(TransformContext context) {
        Map<String, Accessor> accessors = collectAccessors(context);
        if (accessors.isEmpty()) {
            return 0;
        }

        int total = 0;
        int passChanges;
        int passes = 0;
        do {
            passChanges = 0;
            passChanges += inlineAccessorArrayLoads(context, accessors);
            passChanges += inlineKnownScalarGetters(context, accessors);
            passChanges += removeIgnoredGetterCalls(context, accessors);
            passChanges += exposeRemainingGetterFields(context, accessors);
            passChanges += removeDeadSetterCalls(context, accessors);
            passChanges += removeDeadAccessorsAndFields(context);
            total += passChanges;
        } while (passChanges > 0 && ++passes < 4);
        return total;
    }

    private static Map<String, Accessor> collectAccessors(TransformContext context) {
        Map<String, Accessor> result = new HashMap<>();
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            ClassNode owner = jarClass.node();
            for (MethodNode method : owner.methods) {
                if (context.isMethodExcluded(owner, method) || (method.access & ACC_STATIC) == 0) {
                    continue;
                }
                detectGetter(owner, method).ifPresent(accessor -> result.put(methodKey(owner.name, method), accessor));
                detectSetter(owner, method).ifPresent(accessor -> result.put(methodKey(owner.name, method), accessor));
            }
        }
        return result;
    }

    private static Optional<Accessor> detectGetter(ClassNode owner, MethodNode method) {
        Type returnType = Type.getReturnType(method.desc);
        if (Type.getArgumentTypes(method.desc).length != 0 || returnType.getSort() == Type.VOID) {
            return Optional.empty();
        }
        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        if (insns.size() != 2
                || !(insns.get(0) instanceof FieldInsnNode field)
                || field.getOpcode() != GETSTATIC
                || !field.owner.equals(owner.name)
                || insns.get(1).getOpcode() != AsmHelper.returnOpcodeFor(returnType)
                || !field.desc.equals(returnType.getDescriptor())) {
            return Optional.empty();
        }
        return Optional.of(new Accessor(Kind.GETTER, field.owner, field.name, field.desc));
    }

    private static Optional<Accessor> detectSetter(ClassNode owner, MethodNode method) {
        Type[] args = Type.getArgumentTypes(method.desc);
        if (args.length != 1 || Type.getReturnType(method.desc).getSort() != Type.VOID) {
            return Optional.empty();
        }
        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        if (insns.size() != 3
                || !isLoad0(insns.get(0), args[0])
                || !(insns.get(1) instanceof FieldInsnNode field)
                || field.getOpcode() != PUTSTATIC
                || !field.owner.equals(owner.name)
                || !field.desc.equals(args[0].getDescriptor())
                || insns.get(2).getOpcode() != RETURN) {
            return Optional.empty();
        }
        return Optional.of(new Accessor(Kind.SETTER, field.owner, field.name, field.desc));
    }

    private static boolean isLoad0(AbstractInsnNode insn, Type type) {
        int opcode = insn.getOpcode();
        int expected = switch (type.getSort()) {
            case Type.LONG -> LLOAD;
            case Type.FLOAT -> FLOAD;
            case Type.DOUBLE -> DLOAD;
            case Type.ARRAY, Type.OBJECT -> ALOAD;
            default -> ILOAD;
        };
        return insn instanceof org.objectweb.asm.tree.VarInsnNode load && opcode == expected && load.var == 0;
    }

    private static int inlineAccessorArrayLoads(TransformContext context, Map<String, Accessor> accessors) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof MethodInsnNode call) || call.getOpcode() != INVOKESTATIC) {
                        continue;
                    }
                    Accessor accessor = accessors.get(methodKey(call.owner, call.name, call.desc));
                    if (accessor == null
                            || accessor.kind != Kind.GETTER
                            || !accessor.desc.startsWith("[")
                            || context.isFieldExcluded(accessor.owner, accessor.name, accessor.desc)) {
                        continue;
                    }
                    AbstractInsnNode indexInsn = AsmHelper.nextReal(call);
                    AbstractInsnNode arrayLoad = AsmHelper.nextReal(indexInsn);
                    Optional<Integer> index = AsmHelper.intValue(indexInsn);
                    Optional<Object> known = context.knownValues().getStatic(accessor.owner, accessor.name, accessor.desc);
                    if (index.isEmpty() || known.isEmpty() || arrayLoad == null || !isArrayLoad(arrayLoad.getOpcode())) {
                        continue;
                    }
                    Object value = arrayValue(known.get(), index.get(), arrayLoad.getOpcode());
                    if (value == null || !canInline(value)) {
                        continue;
                    }
                    method.instructions.insertBefore(call, AsmHelper.pushConstant(value));
                    AsmHelper.removeInclusive(method.instructions, call, arrayLoad);
                    changes++;
                }
            }
        }
        return changes;
    }

    private static int inlineKnownScalarGetters(TransformContext context, Map<String, Accessor> accessors) {
        ReferenceCounter.Usage usage = ReferenceCounter.scan(context);
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof MethodInsnNode call) || call.getOpcode() != INVOKESTATIC) {
                        continue;
                    }
                    Accessor accessor = accessors.get(methodKey(call.owner, call.name, call.desc));
                    if (accessor == null
                            || accessor.kind != Kind.GETTER
                            || !isPrivateStaticField(context, accessor)
                            || usage.fieldWrites(accessor.owner, accessor.name, accessor.desc) > 1
                            || context.isFieldExcluded(accessor.owner, accessor.name, accessor.desc)) {
                        continue;
                    }
                    Optional<Object> known = context.knownValues().getStatic(accessor.owner, accessor.name, accessor.desc);
                    if (known.isEmpty() || !canInline(known.get())) {
                        continue;
                    }
                    method.instructions.insertBefore(call, AsmHelper.pushConstant(known.get()));
                    method.instructions.remove(call);
                    changes++;
                }
            }
        }
        return changes;
    }

    private static int removeIgnoredGetterCalls(TransformContext context, Map<String, Accessor> accessors) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof MethodInsnNode call) || call.getOpcode() != INVOKESTATIC) {
                        continue;
                    }
                    Accessor accessor = accessors.get(methodKey(call.owner, call.name, call.desc));
                    AbstractInsnNode next = AsmHelper.nextReal(call);
                    if (accessor == null
                            || accessor.kind != Kind.GETTER
                            || !call.owner.equals(jarClass.node().name)
                            || (context.findMethod(call.owner, call.name, call.desc)
                            .map(target -> (target.access & ACC_PRIVATE) == 0).orElse(true))
                            || next == null
                            || next.getOpcode() != popOpcode(accessor.desc)) {
                        continue;
                    }
                    AsmHelper.removeInclusive(method.instructions, call, next);
                    changes++;
                }
            }
        }
        return changes;
    }

    private static int exposeRemainingGetterFields(TransformContext context, Map<String, Accessor> accessors) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof MethodInsnNode call) || call.getOpcode() != INVOKESTATIC) {
                        continue;
                    }
                    Accessor accessor = accessors.get(methodKey(call.owner, call.name, call.desc));
                    if (accessor == null
                            || accessor.kind != Kind.GETTER
                            || context.isFieldExcluded(accessor.owner, accessor.name, accessor.desc)) {
                        continue;
                    }
                    method.instructions.insertBefore(call, new FieldInsnNode(GETSTATIC, accessor.owner, accessor.name, accessor.desc));
                    method.instructions.remove(call);
                    changes++;
                }
            }
        }
        return changes;
    }

    private static int removeDefaultSetterCalls(TransformContext context, Map<String, Accessor> accessors) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof MethodInsnNode call) || call.getOpcode() != INVOKESTATIC) {
                        continue;
                    }
                    Accessor accessor = accessors.get(methodKey(call.owner, call.name, call.desc));
                    if (accessor == null
                            || accessor.kind != Kind.SETTER
                            || !isArtifactField(accessor.desc)
                            || context.isFieldExcluded(accessor.owner, accessor.name, accessor.desc)) {
                        continue;
                    }
                    AbstractInsnNode producer = AsmHelper.previousReal(call);
                    if (!isDefaultValueProducer(method, producer, accessor.desc)) {
                        continue;
                    }
                    AsmHelper.removeInclusive(method.instructions, producer, call);
                    changes++;
                }
            }
        }
        return changes;
    }

    private static boolean isDefaultValueProducer(MethodNode method, AbstractInsnNode insn, String desc) {
        if (insn == null) {
            return false;
        }
        if (insn instanceof VarInsnNode load && isLoadForDesc(load, desc)) {
            AbstractInsnNode stored = findPreviousLocalStoreProducer(method, load, desc);
            return stored != null && isDirectDefaultValue(stored, desc);
        }
        return isDirectDefaultValue(insn, desc);
    }

    private static boolean isDirectDefaultValue(AbstractInsnNode insn, String desc) {
        if (desc.startsWith("[") || desc.startsWith("L")) {
            return insn.getOpcode() == ACONST_NULL;
        }
        return switch (desc) {
            case "J" -> insn.getOpcode() == LCONST_0;
            case "F" -> insn.getOpcode() == FCONST_0;
            case "D" -> insn.getOpcode() == DCONST_0;
            default -> AsmHelper.intValue(insn).orElse(Integer.MIN_VALUE) == 0;
        };
    }

    private static AbstractInsnNode findPreviousLocalStoreProducer(MethodNode method, VarInsnNode load, String desc) {
        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        int loadIndex = insns.indexOf(load);
        if (loadIndex < 0) {
            return null;
        }
        for (int i = loadIndex - 1; i >= 0 && i >= loadIndex - 80; i--) {
            AbstractInsnNode insn = insns.get(i);
            if (!(insn instanceof VarInsnNode store) || !isStoreForDesc(store, desc) || store.var != load.var) {
                continue;
            }
            return i > 0 ? insns.get(i - 1) : null;
        }
        return null;
    }

    private static boolean isLoadForDesc(VarInsnNode insn, String desc) {
        return insn.getOpcode() == localLoadOpcode(desc);
    }

    private static boolean isStoreForDesc(VarInsnNode insn, String desc) {
        return insn.getOpcode() == localStoreOpcode(desc);
    }

    private static int localLoadOpcode(String desc) {
        return switch (Type.getType(desc).getSort()) {
            case Type.LONG -> LLOAD;
            case Type.FLOAT -> FLOAD;
            case Type.DOUBLE -> DLOAD;
            case Type.ARRAY, Type.OBJECT -> ALOAD;
            default -> ILOAD;
        };
    }

    private static int localStoreOpcode(String desc) {
        return switch (Type.getType(desc).getSort()) {
            case Type.LONG -> LSTORE;
            case Type.FLOAT -> FSTORE;
            case Type.DOUBLE -> DSTORE;
            case Type.ARRAY, Type.OBJECT -> ASTORE;
            default -> ISTORE;
        };
    }

    private static int removeDeadSetterCalls(TransformContext context, Map<String, Accessor> accessors) {
        ReferenceCounter.Usage usage = ReferenceCounter.scan(context);
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof MethodInsnNode call) || call.getOpcode() != INVOKESTATIC) {
                        continue;
                    }
                    Accessor accessor = accessors.get(methodKey(call.owner, call.name, call.desc));
                      if (accessor == null
                              || accessor.kind != Kind.SETTER
                              || !isArtifactField(accessor.desc)
                              || !isPrivateStaticField(context, accessor)
                              || usage.fieldReads(accessor.owner, accessor.name, accessor.desc) != 0
                              || context.isFieldExcluded(accessor.owner, accessor.name, accessor.desc)) {
                        continue;
                    }
                    removeSetterInvocation(method, call, accessor.desc);
                    changes++;
                }
            }
        }
        return changes;
    }

    private static int removeNullGuardSetters(TransformContext context, Map<String, Accessor> accessors) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof MethodInsnNode getterCall) || getterCall.getOpcode() != INVOKESTATIC) {
                        continue;
                    }
                    Accessor getter = accessors.get(methodKey(getterCall.owner, getterCall.name, getterCall.desc));
                    AbstractInsnNode jumpInsn = AsmHelper.nextReal(getterCall);
                    if (getter == null
                            || getter.kind != Kind.GETTER
                            || !isArtifactField(getter.desc)
                            || !(jumpInsn instanceof JumpInsnNode jump)
                            || (jump.getOpcode() != IFNULL && jump.getOpcode() != IFNONNULL)) {
                        continue;
                    }
                    MethodInsnNode setterCall = findSetterBeforeLabel(jumpInsn, jump, accessors, getter);
                    if (setterCall == null) {
                        continue;
                    }
                    AsmHelper.removeInclusive(method.instructions, getterCall, setterCall);
                    changes++;
                }
            }
        }
        return changes;
    }

    private static MethodInsnNode findSetterBeforeLabel(AbstractInsnNode jumpInsn,
                                                       JumpInsnNode jump,
                                                       Map<String, Accessor> accessors,
                                                       Accessor getter) {
        AbstractInsnNode cursor = AsmHelper.nextReal(jumpInsn);
        int scanned = 0;
        while (cursor != null && cursor != jump.label && scanned++ < 40) {
            if (cursor instanceof MethodInsnNode call && call.getOpcode() == INVOKESTATIC) {
                Accessor setter = accessors.get(methodKey(call.owner, call.name, call.desc));
                if (setter != null
                        && setter.kind == Kind.SETTER
                        && setter.owner.equals(getter.owner)
                        && setter.name.equals(getter.name)
                        && setter.desc.equals(getter.desc)) {
                    return call;
                }
            }
            cursor = AsmHelper.nextReal(cursor);
        }
        return null;
    }

    private static void removeSetterInvocation(MethodNode method, MethodInsnNode call, String desc) {
        AbstractInsnNode producer = AsmHelper.previousReal(call);
        if (producer instanceof TypeInsnNode type && type.getOpcode() == ANEWARRAY) {
            AbstractInsnNode size = AsmHelper.previousReal(type);
            if (AsmHelper.intValue(size).isPresent()) {
                AsmHelper.removeInclusive(method.instructions, size, call);
                return;
            }
        }
        if (producer instanceof IntInsnNode array && array.getOpcode() == NEWARRAY) {
            AbstractInsnNode size = AsmHelper.previousReal(array);
            if (AsmHelper.intValue(size).isPresent()) {
                AsmHelper.removeInclusive(method.instructions, size, call);
                return;
            }
        }
        method.instructions.insertBefore(call, new InsnNode(popOpcode(desc)));
        method.instructions.remove(call);
    }

    private static boolean isArrayLoad(int opcode) {
        return opcode >= IALOAD && opcode <= SALOAD;
    }

    private static int popOpcode(String desc) {
        return Type.getType(desc).getSize() == 2 ? POP2 : POP;
    }

    private static boolean isArtifactField(String desc) {
        return desc.startsWith("[")
                || desc.equals("Ljava/lang/String;")
                || desc.equals("I")
                || desc.equals("Z")
                || desc.equals("B")
                || desc.equals("C")
                || desc.equals("S")
                || desc.equals("J")
                || desc.equals("F")
                || desc.equals("D");
    }

    private static int removeDeadAccessorsAndFields(TransformContext context) {
        ReferenceCounter.Usage usage = ReferenceCounter.scan(context);
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            Iterator<MethodNode> methods = jarClass.node().methods.iterator();
            while (methods.hasNext()) {
                MethodNode method = methods.next();
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                Optional<Accessor> accessor = detectGetter(jarClass.node(), method);
                if (accessor.isEmpty()) {
                    accessor = detectSetter(jarClass.node(), method);
                }
                  if (accessor.isEmpty()
                          || !isArtifactField(accessor.get().desc)
                          || (method.access & ACC_PRIVATE) == 0
                          || (method.access & ACC_STATIC) == 0) {
                    continue;
                }
                if (usage.methodCalls(jarClass.node().name, method.name, method.desc) == 0) {
                    methods.remove();
                    changes++;
                }
            }
        }

        if (changes > 0) {
            usage = ReferenceCounter.scan(context);
        }
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            Iterator<FieldNode> fields = jarClass.node().fields.iterator();
            while (fields.hasNext()) {
                FieldNode field = fields.next();
                  if (context.isFieldExcluded(jarClass.node(), field)
                          || (field.access & ACC_PRIVATE) == 0
                          || (field.access & ACC_STATIC) == 0
                        || !isArtifactField(field.desc)
                        || usage.fieldReads(jarClass.node().name, field.name, field.desc) != 0
                        || usage.fieldWrites(jarClass.node().name, field.name, field.desc) != 0) {
                    continue;
                }
                fields.remove();
                changes++;
            }
        }
        return changes;
    }

    private static boolean isPrivateStaticField(TransformContext context, Accessor accessor) {
        return context.findClass(accessor.owner).map(owner -> {
            for (FieldNode field : owner.fields) {
                if (field.name.equals(accessor.name) && field.desc.equals(accessor.desc)) {
                    return (field.access & ACC_PRIVATE) != 0 && (field.access & ACC_STATIC) != 0;
                }
            }
            return false;
        }).orElse(false);
    }

    private static Object arrayValue(Object array, int index, int opcode) {
        try {
            if (opcode == AALOAD && array instanceof Object[] values) {
                return values[index];
            }
            if (opcode == IALOAD && array instanceof int[] values) {
                return values[index];
            }
            if (opcode == LALOAD && array instanceof long[] values) {
                return values[index];
            }
            if (opcode == FALOAD && array instanceof float[] values) {
                return values[index];
            }
            if (opcode == DALOAD && array instanceof double[] values) {
                return values[index];
            }
            if (opcode == BALOAD && array instanceof byte[] values) {
                return (int) values[index];
            }
            if (opcode == BALOAD && array instanceof boolean[] values) {
                return values[index] ? 1 : 0;
            }
            if (opcode == CALOAD && array instanceof char[] values) {
                return (int) values[index];
            }
            if (opcode == SALOAD && array instanceof short[] values) {
                return (int) values[index];
            }
        } catch (Throwable ignored) {
        }
        return null;
    }

    private static boolean canInline(Object value) {
        return value instanceof String
                || value instanceof Integer
                || value instanceof Long
                || value instanceof Float
                || value instanceof Double
                || value instanceof Boolean
                || value instanceof Byte
                || value instanceof Short
                || value instanceof Character;
    }

    private static String methodKey(String owner, MethodNode method) {
        return methodKey(owner, method.name, method.desc);
    }

    private static String methodKey(String owner, String name, String desc) {
        return owner + "." + name + desc;
    }

    private enum Kind {
        GETTER,
        SETTER
    }

    private record Accessor(Kind kind, String owner, String name, String desc) {
    }
}
