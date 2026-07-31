package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

class PeepholeCleanupTransformerTest implements Opcodes {
    @Test
    void removesOnlySideEffectFreeDiscardedExpressions() {
        ClassNode holder = owner("test/Holder");
        holder.fields.add(new FieldNode(ACC_PUBLIC | ACC_STATIC, "value", "I", null, null));

        ClassNode owner = owner("test/PureDiscards");
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "run", "()V", null, null);
        method.instructions.add(new LdcInsnNode(91L));
        method.instructions.add(new VarInsnNode(LSTORE, 0));
        method.instructions.add(new InsnNode(ICONST_1));
        method.instructions.add(new InsnNode(ICONST_2));
        method.instructions.add(new VarInsnNode(LLOAD, 0));
        method.instructions.add(new InsnNode(L2I));
        method.instructions.add(new InsnNode(POP));
        method.instructions.add(new InsnNode(POP));
        method.instructions.add(new InsnNode(POP));
        method.instructions.add(new FieldInsnNode(GETSTATIC, holder.name, "value", "I"));
        method.instructions.add(new InsnNode(POP));
        method.instructions.add(new InsnNode(RETURN));
        method.maxLocals = 2;
        method.maxStack = 3;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner, holder);
        context.knownValues().putStatic(holder.name, "value", "I", 7);

        assertTrue(new PeepholeCleanupTransformer().transform(context) > 0);
        assertEquals(3, realInstructionCount(method));
        assertTrue(hasOpcode(method, GETSTATIC));
        assertTrue(hasOpcode(method, POP));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    private static int realInstructionCount(MethodNode method) {
        int result = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn.getOpcode() >= 0) {
                result++;
            }
        }
        return result;
    }

    private static boolean hasOpcode(MethodNode method, int opcode) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn.getOpcode() == opcode) {
                return true;
            }
        }
        return false;
    }

    private static ClassNode owner(String name) {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = name;
        owner.superName = "java/lang/Object";
        return owner;
    }
}
