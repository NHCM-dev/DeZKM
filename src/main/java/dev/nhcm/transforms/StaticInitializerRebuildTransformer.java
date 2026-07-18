package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;

import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Optional;

public final class StaticInitializerRebuildTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "static-init-rebuild";
    }

    @Override
    public int transform(TransformContext context) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            MethodNode clinit = findClinit(jarClass);
            if (clinit == null || context.isMethodExcluded(jarClass.node(), clinit)) {
                continue;
            }
            Map<String, Assignment> assignments = collectRebuildableAssignments(context, jarClass.node(), clinit);
            if (assignments.isEmpty()) {
                continue;
            }
            if (isAlreadyRebuilt(clinit, assignments)) {
                continue;
            }
            rebuild(clinit, assignments);
            changes++;
        }
        return changes;
    }

    private Map<String, Assignment> collectRebuildableAssignments(TransformContext context, ClassNode owner, MethodNode clinit) {
        Map<String, Assignment> assignments = new LinkedHashMap<>();
        boolean sawPutstatic = false;
        for (AbstractInsnNode insn : clinit.instructions.toArray()) {
            if (insn instanceof InvokeDynamicInsnNode) {
                return Map.of();
            }
            if (insn instanceof MethodInsnNode call && !isSafeClinitCall(call)) {
                return Map.of();
            }
            if (!(insn instanceof FieldInsnNode field)) {
                continue;
            }
            if (field.getOpcode() == PUTSTATIC) {
                sawPutstatic = true;
                if (!field.owner.equals(owner.name)) {
                    return Map.of();
                }
                if (context.isFieldExcluded(field.owner, field.name, field.desc)) {
                    return Map.of();
                }
                Optional<Object> known = context.knownValues().getStatic(field.owner, field.name, field.desc);
                if (known.isEmpty() || !canInline(known.get())) {
                    return Map.of();
                }
                assignments.put(field.name + ":" + field.desc, new Assignment(field.owner, field.name, field.desc, known.get()));
            } else if (field.getOpcode() == PUTSTATIC || !isSafeClinitFieldRead(field)) {
                return Map.of();
            }
        }
        return sawPutstatic ? assignments : Map.of();
    }

    private static boolean isSafeClinitCall(MethodInsnNode call) {
        if (call.owner.equals("java/lang/String")
                || call.owner.equals("java/lang/StringBuilder")
                || call.owner.equals("java/lang/StringBuffer")
                || call.owner.equals("java/lang/Object")) {
            return true;
        }
        return call.owner.startsWith("javax/crypto/")
                || call.owner.equals("javax/crypto/Cipher")
                || call.owner.equals("javax/crypto/SecretKeyFactory")
                || call.owner.startsWith("java/security/")
                || call.owner.startsWith("java/nio/charset/")
                || call.owner.equals("java/lang/Class")
                || call.owner.equals("java/lang/Integer")
                || call.owner.equals("java/lang/Long")
                || call.owner.equals("java/lang/Float")
                || call.owner.equals("java/lang/Double")
                || call.owner.equals("java/lang/Boolean")
                || call.owner.equals("java/lang/Character")
                || call.owner.equals("java/lang/Short")
                || call.owner.equals("java/lang/Byte");
    }

    private static boolean isSafeClinitFieldRead(FieldInsnNode field) {
        if (field.getOpcode() != GETSTATIC) {
            return false;
        }
        if (!field.desc.equals("Ljava/lang/Class;")) {
            return false;
        }
        return field.owner.startsWith("java/lang/");
    }

    private static void rebuild(MethodNode clinit, Map<String, Assignment> assignments) {
        while (clinit.instructions.getFirst() != null) {
            clinit.instructions.remove(clinit.instructions.getFirst());
        }

        InsnList replacement = new InsnList();
        for (Assignment assignment : assignments.values()) {
            replacement.add(AsmHelper.pushConstant(assignment.value));
            replacement.add(new FieldInsnNode(PUTSTATIC, assignment.owner, assignment.name, assignment.desc));
        }
        replacement.add(new InsnNode(RETURN));
        clinit.instructions.add(replacement);
        clinit.tryCatchBlocks.clear();
        if (clinit.localVariables != null) {
            clinit.localVariables.clear();
        }
    }

    private static boolean isAlreadyRebuilt(MethodNode clinit, Map<String, Assignment> assignments) {
        java.util.List<AbstractInsnNode> insns = AsmHelper.realInstructions(clinit);
        if (insns.size() != assignments.size() * 2 + 1 || insns.get(insns.size() - 1).getOpcode() != RETURN) {
            return false;
        }

        int index = 0;
        for (Assignment assignment : assignments.values()) {
            Optional<Object> constant = AsmHelper.constantValue(insns.get(index++));
            if (constant.isEmpty() || !normalized(constant.get()).equals(normalized(assignment.value))) {
                return false;
            }
            AbstractInsnNode putInsn = insns.get(index++);
            if (!(putInsn instanceof FieldInsnNode put)
                    || put.getOpcode() != PUTSTATIC
                    || !put.owner.equals(assignment.owner)
                    || !put.name.equals(assignment.name)
                    || !put.desc.equals(assignment.desc)) {
                return false;
            }
        }
        return true;
    }

    private static Object normalized(Object value) {
        if (value instanceof Boolean bool) {
            return bool ? 1 : 0;
        }
        if (value instanceof Character c) {
            return (int) c;
        }
        if (value instanceof Byte || value instanceof Short) {
            return ((Number) value).intValue();
        }
        return value;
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

    private static MethodNode findClinit(JarClass jarClass) {
        for (MethodNode method : jarClass.node().methods) {
            if (method.name.equals("<clinit>") && method.desc.equals("()V")) {
                return method;
            }
        }
        return null;
    }

    private record Assignment(String owner, String name, String desc, Object value) {
    }
}
