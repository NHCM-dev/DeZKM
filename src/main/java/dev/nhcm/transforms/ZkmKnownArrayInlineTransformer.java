package dev.nhcm.transforms;

import dev.nhcm.analysis.ReferenceCounter;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

public final class ZkmKnownArrayInlineTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "known-array-inline";
    }

    @Override
    public int transform(TransformContext context) {
        int total = 0;
        int passChanges;
        int passes = 0;
        do {
            passChanges = 0;
            ReferenceCounter.Usage usage = ReferenceCounter.scan(context);
            for (JarClass jarClass : context.classes()) {
                if (context.isClassExcluded(jarClass)) {
                    continue;
                }
                for (MethodNode method : jarClass.node().methods) {
                    if (context.isMethodExcluded(jarClass.node(), method)) {
                        continue;
                    }
                    passChanges += replaceDirectStaticArrayLoads(
                            context, usage, jarClass.node().name, method);
                    passChanges += replaceLocalStaticArrayLoads(context, usage, jarClass.node().name, method);
                    passChanges += removeDeadStaticArrayLocalStores(
                            context, jarClass.node().name, method);
                }
            }
            total += passChanges;
        } while (passChanges > 0 && ++passes < 6);
        return total;
    }

    private static int replaceDirectStaticArrayLoads(TransformContext context,
                                                     ReferenceCounter.Usage usage,
                                                     String currentOwner,
                                                     MethodNode method) {
        if (method.name.equals("<clinit>")) {
            return 0;
        }
        int changes = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof FieldInsnNode field)
                    || field.getOpcode() != GETSTATIC
                    || !field.desc.startsWith("[")
                    || !field.owner.equals(currentOwner)
                    || !safeArrayField(context, usage, field.owner, field.name, field.desc)
                    || context.isFieldExcluded(field.owner, field.name, field.desc)) {
                continue;
            }
            AbstractInsnNode indexInsn = AsmHelper.nextReal(field);
            AbstractInsnNode arrayLoad = AsmHelper.nextReal(indexInsn);
            Optional<Integer> index = AsmHelper.intValue(indexInsn);
            if (index.isEmpty() || arrayLoad == null || !isArrayLoad(arrayLoad.getOpcode())) {
                continue;
            }
            Optional<Object> known = context.knownValues().getStatic(field.owner, field.name, field.desc);
            if (known.isEmpty()) {
                continue;
            }
            Object value = getArrayValue(known.get(), index.get(), arrayLoad.getOpcode());
            if (value == null || !canInline(value)) {
                continue;
            }
            InsnList replacement = new InsnList();
            replacement.add(AsmHelper.pushConstant(value));
            method.instructions.insertBefore(field, replacement);
            AsmHelper.removeInclusive(method.instructions, field, arrayLoad);
            changes++;
        }
        return changes;
    }

    private static int replaceLocalStaticArrayLoads(TransformContext context,
                                                    ReferenceCounter.Usage usage,
                                                    String owner,
                                                    MethodNode method) {
        if (method.name.equals("<clinit>")) {
            return 0;
        }
        int changes = 0;
        AbstractInsnNode[] insns = method.instructions.toArray();
        Map<Integer, FieldRef> stableLocals = stableArrayLocals(context, usage, method);

        for (AbstractInsnNode insn : insns) {
            if (!(insn instanceof VarInsnNode load) || load.getOpcode() != ALOAD) {
                continue;
            }
            FieldRef field = stableLocals.get(load.var);
            if (field == null) {
                continue;
            }
            AbstractInsnNode indexInsn = AsmHelper.nextReal(load);
            AbstractInsnNode arrayLoad = AsmHelper.nextReal(indexInsn);
            Optional<Integer> index = AsmHelper.intValue(indexInsn);
            if (index.isEmpty() || arrayLoad == null || !isArrayLoad(arrayLoad.getOpcode())) {
                continue;
            }
            Optional<Object> known = context.knownValues().getStatic(field.owner, field.name, field.desc);
            if (known.isEmpty()) {
                continue;
            }
            Object value = getArrayValue(known.get(), index.get(), arrayLoad.getOpcode());
            if (value == null || !canInline(value)) {
                continue;
            }
            InsnList replacement = new InsnList();
            replacement.add(AsmHelper.pushConstant(value));
            method.instructions.insertBefore(load, replacement);
            AsmHelper.removeInclusive(method.instructions, load, arrayLoad);
            changes++;
        }
        return changes;
    }

    private static Map<Integer, FieldRef> stableArrayLocals(TransformContext context,
                                                           ReferenceCounter.Usage usage,
                                                           MethodNode method) {
        Map<Integer, FieldRef> result = new HashMap<>();
        Set<Integer> invalid = new HashSet<>();
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof VarInsnNode store) || store.getOpcode() != ASTORE) {
                continue;
            }
            AbstractInsnNode producer = AsmHelper.previousReal(store);
            FieldRef candidate = null;
            if (producer instanceof FieldInsnNode field
                    && field.getOpcode() == GETSTATIC
                    && field.desc.startsWith("[")
                    && safeArrayField(context, usage, field.owner, field.name, field.desc)
                    && !context.isFieldExcluded(field.owner, field.name, field.desc)
                    && context.knownValues().getStatic(field.owner, field.name, field.desc).isPresent()) {
                candidate = new FieldRef(field.owner, field.name, field.desc);
            }
            FieldRef previous = result.get(store.var);
            if (candidate == null || invalid.contains(store.var)
                    || previous != null && !previous.equals(candidate)) {
                result.remove(store.var);
                invalid.add(store.var);
            } else {
                result.put(store.var, candidate);
            }
        }
        return result;
    }

    private static boolean safeArrayField(TransformContext context,
                                          ReferenceCounter.Usage usage,
                                          String ownerName,
                                          String name,
                                          String desc) {
        if (usage.fieldWrites(ownerName, name, desc) > 1) {
            return false;
        }
        return context.findClass(ownerName).map(owner -> {
            for (FieldNode field : owner.fields) {
                if (field.name.equals(name) && field.desc.equals(desc)) {
                    return (field.access & ACC_PRIVATE) != 0 && (field.access & ACC_STATIC) != 0;
                }
            }
            return false;
        }).orElse(false);
    }

    private static int removeDeadStaticArrayLocalStores(TransformContext context,
                                                        String currentOwner,
                                                        MethodNode method) {
        if (method.name.equals("<clinit>")) {
            return 0;
        }
        int changes = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof VarInsnNode store) || store.getOpcode() != ASTORE) {
                continue;
            }
            AbstractInsnNode producer = AsmHelper.previousReal(store);
            if (!(producer instanceof FieldInsnNode field)
                    || field.getOpcode() != GETSTATIC
                    || !field.desc.startsWith("[")
                    || !field.owner.equals(currentOwner)
                    || context.isFieldExcluded(field.owner, field.name, field.desc)
                    || hasLoadOfLocal(method, store.var)) {
                continue;
            }
            AsmHelper.removeInclusive(method.instructions, producer, store);
            changes++;
        }
        return changes;
    }

    private static boolean hasLoadOfLocal(MethodNode method, int var) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof VarInsnNode load && load.getOpcode() == ALOAD && load.var == var) {
                return true;
            }
        }
        return false;
    }

    private static boolean isArrayLoad(int opcode) {
        return opcode >= IALOAD && opcode <= SALOAD;
    }

    private static Object getArrayValue(Object array, int index, int opcode) {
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

    private record FieldRef(String owner, String name, String desc) {
    }
}
