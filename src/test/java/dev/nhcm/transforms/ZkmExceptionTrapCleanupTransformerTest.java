package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TryCatchBlockNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ZkmExceptionTrapCleanupTransformerTest implements Opcodes {
    @Test
    void removesCatchBlocksThatOnlyRethrowTheCaughtException() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/RethrowTrap";
        owner.superName = "java/lang/Object";

        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "run", "()V", null, null);
        LabelNode start = new LabelNode();
        LabelNode end = new LabelNode();
        LabelNode handler = new LabelNode();
        LabelNode done = new LabelNode();
        method.instructions.add(start);
        method.instructions.add(new InsnNode(NOP));
        method.instructions.add(new JumpInsnNode(GOTO, done));
        method.instructions.add(end);
        method.instructions.add(handler);
        method.instructions.add(new InsnNode(ATHROW));
        method.instructions.add(done);
        method.instructions.add(new InsnNode(RETURN));
        method.tryCatchBlocks.add(new TryCatchBlockNode(
                start, end, handler, "java/lang/NumberFormatException"));
        method.maxStack = 1;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        assertTrue(new ZkmExceptionTrapCleanupTransformer().transform(context) > 0);
        assertTrue(method.tryCatchBlocks.isEmpty());
        assertEquals(0, countOpcode(method, ATHROW));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    private static int countOpcode(MethodNode method, int opcode) {
        int count = 0;
        for (org.objectweb.asm.tree.AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn.getOpcode() == opcode) {
                count++;
            }
        }
        return count;
    }
}
