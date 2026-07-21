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
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.MethodNode;

import java.util.Iterator;
import java.util.Optional;

public final class StaticConstantPromoteTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "static-constant-promote";
    }

    @Override
    public int transform(TransformContext context) {
        ReferenceCounter.Usage usage = ReferenceCounter.scan(context);
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            MethodNode clinit = findClinit(jarClass);
            if (clinit == null || context.isMethodExcluded(jarClass.node(), clinit)) {
                continue;
            }
            for (AbstractInsnNode insn : clinit.instructions.toArray()) {
                if (!(insn instanceof FieldInsnNode put)
                        || put.getOpcode() != PUTSTATIC
                        || !put.owner.equals(jarClass.node().name)
                        || context.isFieldExcluded(put.owner, put.name, put.desc)) {
                    continue;
                }
                FieldNode field = findField(jarClass, put.name, put.desc);
                if (field == null || !canHaveConstantValue(field) || usage.fieldWrites(put.owner, put.name, put.desc) != 1) {
                    continue;
                }
                AbstractInsnNode constantInsn = AsmHelper.previousReal(put);
                Optional<Object> constant = AsmHelper.constantValue(constantInsn);
                if (hasReadBefore(clinit, put, field)
                        || constant.isEmpty()
                        || !constantValueCompatible(put.desc, constant.get())) {
                    continue;
                }
                field.value = normalizeForField(put.desc, constant.get());
                AsmHelper.removeInclusive(clinit.instructions, constantInsn, put);
                changes++;
            }
            changes += removeEmptyClinit(jarClass, clinit);
        }
        return changes;
    }

    private static boolean hasReadBefore(MethodNode clinit, FieldInsnNode put, FieldNode field) {
        for (AbstractInsnNode instruction = clinit.instructions.getFirst();
             instruction != null && instruction != put;
             instruction = instruction.getNext()) {
            if (instruction instanceof FieldInsnNode read
                    && read.getOpcode() == GETSTATIC
                    && read.owner.equals(put.owner)
                    && read.name.equals(field.name)
                    && read.desc.equals(field.desc)) {
                return true;
            }
        }
        return false;
    }

    private static boolean canHaveConstantValue(FieldNode field) {
        if ((field.access & ACC_STATIC) == 0 || field.desc.startsWith("[") || field.value != null) {
            return false;
        }
        return switch (field.desc) {
            case "I", "Z", "B", "C", "S", "J", "F", "D", "Ljava/lang/String;" -> true;
            default -> false;
        };
    }

    private static boolean constantValueCompatible(String desc, Object value) {
        return switch (desc) {
            case "I", "Z", "B", "C", "S" -> value instanceof Integer;
            case "J" -> value instanceof Long;
            case "F" -> value instanceof Float;
            case "D" -> value instanceof Double;
            case "Ljava/lang/String;" -> value instanceof String;
            default -> false;
        };
    }

    private static Object normalizeForField(String desc, Object value) {
        if (desc.equals("Z")) {
            return ((Integer) value) != 0 ? 1 : 0;
        }
        if (desc.equals("B")) {
            return (int) (byte) ((Integer) value).intValue();
        }
        if (desc.equals("C")) {
            return (int) (char) ((Integer) value).intValue();
        }
        if (desc.equals("S")) {
            return (int) (short) ((Integer) value).intValue();
        }
        return value;
    }

    private static int removeEmptyClinit(JarClass jarClass, MethodNode clinit) {
        java.util.List<AbstractInsnNode> real = AsmHelper.realInstructions(clinit);
        if (real.size() == 1 && real.get(0).getOpcode() == RETURN) {
            Iterator<MethodNode> iterator = jarClass.node().methods.iterator();
            while (iterator.hasNext()) {
                if (iterator.next() == clinit) {
                    iterator.remove();
                    return 1;
                }
            }
        }
        if (real.isEmpty()) {
            clinit.instructions.add(new InsnNode(RETURN));
            return 1;
        }
        return 0;
    }

    private static MethodNode findClinit(JarClass jarClass) {
        for (MethodNode method : jarClass.node().methods) {
            if (method.name.equals("<clinit>") && method.desc.equals("()V")) {
                return method;
            }
        }
        return null;
    }

    private static FieldNode findField(JarClass jarClass, String name, String desc) {
        for (FieldNode field : jarClass.node().fields) {
            if (field.name.equals(name) && field.desc.equals(desc)) {
                return field;
            }
        }
        return null;
    }
}
