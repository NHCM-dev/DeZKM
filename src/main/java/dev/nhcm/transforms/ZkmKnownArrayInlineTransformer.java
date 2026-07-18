package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.HashMap;
import java.util.Map;
import java.util.Optional;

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
            for (JarClass jarClass : context.classes()) {
                if (context.isClassExcluded(jarClass)) {
                    continue;
                }
                for (MethodNode method : jarClass.node().methods) {
                    if (context.isMethodExcluded(jarClass.node(), method)) {
                        continue;
                    }
                    passChanges += replaceDirectStaticArrayLoads(context, method);
                    passChanges += replaceLocalStaticArrayLoads(context, method);
                    passChanges += removeDeadStaticArrayLocalStores(context, method);
                }
            }
            total += passChanges;
        } while (passChanges > 0 && ++passes < 6);
        return total;
    }

    private static int replaceDirectStaticArrayLoads(TransformContext context, MethodNode method) {
        int changes = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof FieldInsnNode field)
                    || field.getOpcode() != GETSTATIC
                    || !field.desc.startsWith("[")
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

    private static int replaceLocalStaticArrayLoads(TransformContext context, MethodNode method) {
        int changes = 0;
        Map<Integer, FieldRef> localArrays = new HashMap<>();
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof VarInsnNode store && store.getOpcode() == ASTORE) {
                AbstractInsnNode producer = AsmHelper.previousReal(store);
                if (producer instanceof FieldInsnNode field
                        && field.getOpcode() == GETSTATIC
                        && field.desc.startsWith("[")
                        && !context.isFieldExcluded(field.owner, field.name, field.desc)
                        && context.knownValues().getStatic(field.owner, field.name, field.desc).isPresent()) {
                    localArrays.put(store.var, new FieldRef(field.owner, field.name, field.desc));
                } else {
                    localArrays.remove(store.var);
                }
                continue;
            }

            if (!(insn instanceof VarInsnNode load) || load.getOpcode() != ALOAD) {
                continue;
            }
            FieldRef field = localArrays.get(load.var);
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

    private static int removeDeadStaticArrayLocalStores(TransformContext context, MethodNode method) {
        int changes = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof VarInsnNode store) || store.getOpcode() != ASTORE) {
                continue;
            }
            AbstractInsnNode producer = AsmHelper.previousReal(store);
            if (!(producer instanceof FieldInsnNode field)
                    || field.getOpcode() != GETSTATIC
                    || !field.desc.startsWith("[")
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
