package dev.nhcm.analysis;

import dev.nhcm.core.TransformContext;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

/** The exact getter and boolean-negation accessor forms used around ZKM sentinel fields. */
public record ControlAccessor(FieldInsnNode field, boolean inverted) implements Opcodes {
    public static ControlAccessor find(TransformContext context, MethodInsnNode call) {
        if (call.getOpcode() != INVOKESTATIC || !call.desc.startsWith("()")) {
            return null;
        }
        MethodNode method = context.findMethod(call.owner, call.name, call.desc).orElse(null);
        if (method == null || (method.access & ACC_STATIC) == 0
                || (method.access & (ACC_SYNCHRONIZED | ACC_NATIVE | ACC_ABSTRACT)) != 0
                || context.isMethodExcluded(call.owner, call.name, call.desc)
                || method.tryCatchBlocks != null && !method.tryCatchBlocks.isEmpty()) {
            return null;
        }
        var code = AsmHelper.realInstructions(method);
        if (code.isEmpty() || !(code.get(0) instanceof FieldInsnNode field)
                || field.getOpcode() != GETSTATIC || !field.owner.equals(call.owner)
                || !call.desc.equals("()" + field.desc)
                || context.isFieldExcluded(field.owner, field.name, field.desc)) {
            return null;
        }
        if (code.size() == 2 && code.get(1).getOpcode() == AsmHelper.returnOpcodeFor(
                org.objectweb.asm.Type.getType(field.desc))) {
            return new ControlAccessor(field, false);
        }
        if (!field.desc.equals("Z")) {
            return null;
        }
        int branchIndex = 1;
        if (code.size() == 8 && code.get(1) instanceof VarInsnNode store && store.getOpcode() == ISTORE
                && code.get(2) instanceof VarInsnNode load && load.getOpcode() == ILOAD && load.var == store.var) {
            branchIndex = 3;
        }
        if (code.size() != branchIndex + 5 || !(code.get(branchIndex) instanceof JumpInsnNode branch)
                || (branch.getOpcode() != IFEQ && branch.getOpcode() != IFNE)
                || AsmHelper.nextReal(branch.label) != code.get(branchIndex + 3)
                || code.get(branchIndex + 2).getOpcode() != IRETURN
                || code.get(branchIndex + 4).getOpcode() != IRETURN) {
            return null;
        }
        int fall = AsmHelper.intValue(code.get(branchIndex + 1)).orElse(-1);
        int target = AsmHelper.intValue(code.get(branchIndex + 3)).orElse(-1);
        if (fall < 0 || target < 0 || fall + target != 1) {
            return null;
        }
        return new ControlAccessor(field, (branch.getOpcode() == IFEQ ? target : fall) == 1);
    }

    public String fieldKey() {
        return ReferenceCounter.fieldKey(field.owner, field.name, field.desc);
    }

    public Object apply(Object value) {
        return inverted && value instanceof Integer integer ? integer == 0 ? 1 : 0 : value;
    }
}
