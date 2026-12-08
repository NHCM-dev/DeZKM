package dev.nhcm.transforms;

import dev.nhcm.analysis.ControlAccessor;
import dev.nhcm.analysis.ReferenceCounter;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ValueResolver;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LookupSwitchInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;
import org.objectweb.asm.tree.analysis.BasicValue;
import org.objectweb.asm.tree.analysis.Frame;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

/** Proves inductive invariants for the static fields that ZKM uses for opaque branches. */
public final class ZkmControlFieldTransformer implements Transformer, Opcodes {
    private static final Set<String> SAFE_PREFIX_TYPES = Set.of(
            "java/util/HashMap", "java/util/LinkedHashMap", "java/util/ArrayList", "java/util/HashSet",
            "java/util/Random");

    @Override
    public String name() {
        return "zkm-control-fields";
    }

    @Override
    public int transform(TransformContext context) {
        if (!context.options().cleanFlow) {
            return 0;
        }
        int normalized = context.options().closedWorld ? normalizeSelfInitializers(context) : 0;
        ReferenceCounter.Usage usage = ReferenceCounter.scan(context);
        Map<String, List<Site>> stores = new HashMap<>();
        Map<String, List<Site>> calls = new HashMap<>();
        for (JarClass jarClass : context.classes()) {
            for (MethodNode method : jarClass.node().methods) {
                for (AbstractInsnNode insn : method.instructions) {
                    if (insn instanceof FieldInsnNode field && insn.getOpcode() == PUTSTATIC) {
                        stores.computeIfAbsent(fieldKey(field), ignored -> new ArrayList<>())
                                .add(new Site(jarClass.node().name, method, insn));
                    } else if (insn instanceof MethodInsnNode call && insn.getOpcode() == INVOKESTATIC) {
                        String key = ReferenceCounter.methodKey(call.owner, call.name, call.desc);
                        calls.computeIfAbsent(key, ignored -> new ArrayList<>())
                                .add(new Site(jarClass.node().name, method, insn));
                    }
                }
            }
        }

        Map<String, List<Site>> candidates = new LinkedHashMap<>();
        Map<String, Object> assumptions = new LinkedHashMap<>();
        for (JarClass jarClass : context.classes()) {
            ClassNode owner = jarClass.node();
            for (FieldNode field : owner.fields) {
                String key = ReferenceCounter.fieldKey(owner.name, field.name, field.desc);
                List<Site> writes = stores.getOrDefault(key, List.of());
                if (!eligible(context, usage, owner, field, writes)) {
                    continue;
                }
                List<Site> origins = actualWrites(context, usage, writes, calls);
                if (origins == null) {
                    continue;
                }
                Object initial = initialValue(context, owner.name, field, key, origins);
                if (initial != null) {
                    candidates.put(key, origins);
                    assumptions.put(key, initial);
                }
            }
        }
        while (!assumptions.isEmpty()) {
            Map<MethodNode, Map<AbstractInsnNode, Frame<BasicValue>>> analyses = new IdentityHashMap<>();
            List<String> rejected = new ArrayList<>();
            for (Map.Entry<String, Object> known : assumptions.entrySet()) {
                for (Site write : candidates.get(known.getKey())) {
                    Map<AbstractInsnNode, Frame<BasicValue>> frames = analyses.computeIfAbsent(write.method,
                            ignored -> ValueResolver.analyzeStackOnProvenPaths(
                                    context, write.owner, write.method, Map.of(), assumptions));
                    Frame<BasicValue> frame = frames.get(write.instruction);
                    if (!frames.containsKey(write.instruction)
                            || frame != null && !matches(known.getValue(), frame)) {
                        if (context.options().debug) {
                            context.log().debug("Control field " + known.getKey() + " rejected at "
                                    + write.owner + "." + write.method.name + write.method.desc);
                        }
                        rejected.add(known.getKey());
                        break;
                    }
                }
            }
            if (rejected.isEmpty()) {
                break;
            }
            rejected.forEach(assumptions::remove);
        }

        int changes = 0;
        for (Map.Entry<String, Object> known : assumptions.entrySet()) {
            if (context.recordControlField(known.getKey(), known.getValue())) {
                changes++;
            }
        }
        if (changes != 0 && context.options().verbose) {
            context.note("ZKM control fields: proved " + changes + " static field invariants: " + assumptions + ".");
        }
        if (normalized != 0 && context.options().verbose) {
            context.note("ZKM control fields: simplified " + normalized + " self-guarded boolean initializers.");
        }
        return changes + normalized;
    }

    private static int normalizeSelfInitializers(TransformContext context) {
        int changes = 0;
        for (JarClass jar : context.classes()) {
            ClassNode owner = jar.node();
            MethodNode clinit = context.findMethod(owner.name, "<clinit>", "()V").orElse(null);
            if (clinit == null || context.isMethodExcluded(owner, clinit)
                    || clinit.tryCatchBlocks != null && !clinit.tryCatchBlocks.isEmpty()) {
                continue;
            }
            List<AbstractInsnNode> code = AsmHelper.realInstructions(clinit);
            if (code.size() < 5 || !(code.get(1) instanceof JumpInsnNode skip)
                    || (skip.getOpcode() != IFEQ && skip.getOpcode() != IFNE)
                    || AsmHelper.intValue(code.get(2)).orElse(-1) != 1
                    || AsmHelper.nextReal(skip.label) != code.get(4)) {
                continue;
            }
            ControlAccessor read = null;
            if (code.get(0) instanceof FieldInsnNode field && field.getOpcode() == GETSTATIC) {
                read = new ControlAccessor(field, false);
            } else if (code.get(0) instanceof MethodInsnNode call) {
                read = ControlAccessor.find(context, call);
            }
            if (read == null) {
                continue;
            }
            FieldInsnNode readField = read.field();
            if (!readField.owner.equals(owner.name) || !readField.desc.equals("Z")
                    || context.isFieldExcluded(owner.name, readField.name, "Z")
                    || owner.fields.stream().noneMatch(field -> field.name.equals(readField.name)
                        && field.desc.equals("Z") && field.value == null && (field.access & ACC_VOLATILE) == 0)) {
                continue;
            }
            if (skip.getOpcode() == IFEQ && !read.inverted() || skip.getOpcode() == IFNE && read.inverted()) {
                continue;
            }
            FieldInsnNode written = setterTarget(context, owner, code.get(3));
            if (written == null || !fieldKey(written).equals(read.fieldKey()) || !entersFromOnlyEntry(clinit, code)) {
                continue;
            }
            AsmHelper.removeInclusive(clinit.instructions, code.get(0), skip);
            changes++;
        }
        return changes;
    }

    private static FieldInsnNode setterTarget(TransformContext context, ClassNode owner, AbstractInsnNode write) {
        if (write instanceof FieldInsnNode field && field.getOpcode() == PUTSTATIC) {
            return field;
        }
        if (write instanceof MethodInsnNode call && call.getOpcode() == INVOKESTATIC
                && call.owner.equals(owner.name) && call.desc.equals("(Z)V")) {
            MethodNode setter = context.findMethod(call.owner, call.name, call.desc).orElse(null);
            if (setter != null && !context.isMethodExcluded(owner, setter)) {
                List<AbstractInsnNode> code = AsmHelper.realInstructions(setter);
                if (code.size() == 3 && code.get(1) instanceof FieldInsnNode field && field.getOpcode() == PUTSTATIC
                        && isSetter(new Site(owner.name, setter, field))) {
                    return field;
                }
            }
        }
        return null;
    }

    private static boolean entersFromOnlyEntry(MethodNode method, List<AbstractInsnNode> code) {
        Set<AbstractInsnNode> prefix = Set.of(code.get(0), code.get(1), code.get(2), code.get(3));
        for (AbstractInsnNode insn : method.instructions) {
            if (insn instanceof JumpInsnNode jump && prefix.contains(AsmHelper.nextReal(jump.label))
                    || insn instanceof TableSwitchInsnNode table && (prefix.contains(AsmHelper.nextReal(table.dflt))
                        || table.labels.stream().anyMatch(label -> prefix.contains(AsmHelper.nextReal(label))))
                    || insn instanceof LookupSwitchInsnNode lookup && (prefix.contains(AsmHelper.nextReal(lookup.dflt))
                        || lookup.labels.stream().anyMatch(label -> prefix.contains(AsmHelper.nextReal(label))))) {
                return false;
            }
        }
        return true;
    }

    private static boolean eligible(TransformContext context, ReferenceCounter.Usage usage,
                                    ClassNode owner, FieldNode field, List<Site> writes) {
        return ((field.access & ACC_PRIVATE) != 0
                || context.options().closedWorld && (writes.isEmpty() || writes.size() == 1 && isSetter(writes.get(0))))
                && eligibleField(context, usage, owner, field, writes);
    }

    private static boolean eligibleField(TransformContext context, ReferenceCounter.Usage usage,
                                         ClassNode owner, FieldNode field, List<Site> writes) {
        Type type = Type.getType(field.desc);
        return (field.access & ACC_STATIC) != 0 && (field.access & (ACC_FINAL | ACC_VOLATILE)) == 0
                && field.value == null && !context.isFieldExcluded(owner, field)
                && (type.getSort() >= Type.BOOLEAN && type.getSort() <= Type.INT
                    || type.getSort() == Type.OBJECT || type.getSort() == Type.ARRAY)
                && writes.size() <= 32
                && usage.fieldReads(owner.name, field.name, field.desc) >= 2
                && usage.fieldWrites(owner.name, field.name, field.desc) == writes.size();
    }

    private static List<Site> actualWrites(TransformContext context, ReferenceCounter.Usage usage,
                                           List<Site> writes, Map<String, List<Site>> calls) {
        List<Site> result = new ArrayList<>();
        for (Site write : writes) {
            if (!isSetter(write)) {
                result.add(write);
                continue;
            }
            if (!context.options().closedWorld && (write.method.access & ACC_PRIVATE) == 0) {
                return null;
            }
            String key = ReferenceCounter.methodKey(write.owner, write.method.name, write.method.desc);
            List<Site> callsites = calls.getOrDefault(key, List.of());
            if (usage.methodCalls(write.owner, write.method.name, write.method.desc) != callsites.size()) {
                return null;
            }
            result.addAll(callsites);
        }
        return result;
    }

    private static boolean isSetter(Site write) {
        MethodNode method = write.method;
        if ((method.access & ACC_STATIC) == 0
                || (method.access & (ACC_SYNCHRONIZED | ACC_NATIVE)) != 0
                || method.tryCatchBlocks != null && !method.tryCatchBlocks.isEmpty()) {
            return false;
        }
        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        return insns.size() == 3 && insns.get(1) == write.instruction
                && insns.get(0) instanceof VarInsnNode load && load.var == 0
                && (load.getOpcode() == ILOAD || load.getOpcode() == ALOAD)
                && insns.get(2).getOpcode() == RETURN;
    }

    private static Object initialValue(TransformContext context, String owner, FieldNode field,
                                       String key, List<Site> origins) {
        if (field.desc.startsWith("L") || field.desc.startsWith("[")) {
            return ValueResolver.ReferenceConstant.NULL;
        }
        for (Site site : origins) {
            if (site.owner.equals(owner) && site.method.name.equals("<clinit>") && inInitializationPrefix(site, key)) {
                Number value = ValueResolver.numericStackValue(
                        ValueResolver.analyzeNumericStack(context, owner, site.method).get(site.instruction), 0);
                if (value instanceof Integer) {
                    return value;
                }
            }
        }
        return 0;
    }

    private static boolean inInitializationPrefix(Site site, String fieldKey) {
        for (AbstractInsnNode insn = site.method.instructions.getFirst(); insn != site.instruction; insn = insn.getNext()) {
            int opcode = insn.getOpcode();
            if (insn instanceof JumpInsnNode || insn instanceof TableSwitchInsnNode
                    || insn instanceof LookupSwitchInsnNode || insn instanceof InvokeDynamicInsnNode
                    || opcode >= IRETURN && opcode <= RETURN || opcode == ATHROW
                    || opcode == GETFIELD || opcode == PUTFIELD || opcode == MONITORENTER || opcode == MONITOREXIT) {
                return false;
            }
            if (insn instanceof FieldInsnNode field
                    && (!field.owner.equals(site.owner) || fieldKey(field).equals(fieldKey))) {
                return false;
            }
            if (insn instanceof MethodInsnNode call
                    && !(opcode == INVOKESPECIAL && call.name.equals("<init>") && SAFE_PREFIX_TYPES.contains(call.owner)
                        && (call.desc.equals("()V") || call.desc.equals("(I)V")))) {
                return false;
            }
            if (insn instanceof TypeInsnNode type && opcode == NEW && !SAFE_PREFIX_TYPES.contains(type.desc)) {
                return false;
            }
        }
        int anchor = site.method.instructions.indexOf(site.instruction);
        return site.method.tryCatchBlocks == null || site.method.tryCatchBlocks.stream()
                .noneMatch(block -> site.method.instructions.indexOf(block.start) < anchor);
    }

    private static boolean matches(Object expected, Frame<BasicValue> frame) {
        return expected == ValueResolver.ReferenceConstant.NULL
                ? ValueResolver.isNullStackValue(frame, 0)
                : expected.equals(ValueResolver.numericStackValue(frame, 0));
    }

    private static String fieldKey(FieldInsnNode field) {
        return ReferenceCounter.fieldKey(field.owner, field.name, field.desc);
    }

    private record Site(String owner, MethodNode method, AbstractInsnNode instruction) {
    }

}
