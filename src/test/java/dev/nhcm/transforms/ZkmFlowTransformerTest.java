package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ZkmFlowTransformerTest implements Opcodes {
    @Test
    void foldsAProvenNonNullGuardWithoutDroppingTheUnderlyingOperand() {
        ClassNode owner = ownerWithPool();
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "test", "(Ljava/lang/Object;)I", null, null);
        LabelNode realCondition = new LabelNode();
        LabelNode isNull = new LabelNode();
        method.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "pool", "[Ljava/lang/String;"));
        method.instructions.add(new VarInsnNode(ASTORE, 1));
        method.instructions.add(new VarInsnNode(ALOAD, 0));
        method.instructions.add(new VarInsnNode(ALOAD, 1));
        method.instructions.add(new JumpInsnNode(IFNULL, realCondition));
        method.instructions.add(realCondition);
        method.instructions.add(new JumpInsnNode(IFNULL, isNull));
        method.instructions.add(new InsnNode(ICONST_1));
        method.instructions.add(new InsnNode(IRETURN));
        method.instructions.add(isNull);
        method.instructions.add(new InsnNode(ICONST_0));
        method.instructions.add(new InsnNode(IRETURN));
        method.maxLocals = 2;
        method.maxStack = 2;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(owner.name, "pool", "[Ljava/lang/String;", new String[]{"ok"});

        assertEquals(1, new ZkmFlowTransformer().transform(context));
        assertEquals(1, countLocalLoads(method, ALOAD, 0));
        assertEquals(0, countLocalLoads(method, ALOAD, 1));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void leavesAConflictingReferenceLocalUntouched() {
        ClassNode owner = ownerWithPool();
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "test", "(Z)I", null, null);
        LabelNode assignNull = new LabelNode();
        LabelNode assigned = new LabelNode();
        LabelNode isNull = new LabelNode();
        method.instructions.add(new VarInsnNode(ILOAD, 0));
        method.instructions.add(new JumpInsnNode(IFEQ, assignNull));
        method.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "pool", "[Ljava/lang/String;"));
        method.instructions.add(new VarInsnNode(ASTORE, 1));
        method.instructions.add(new JumpInsnNode(GOTO, assigned));
        method.instructions.add(assignNull);
        method.instructions.add(new InsnNode(ACONST_NULL));
        method.instructions.add(new VarInsnNode(ASTORE, 1));
        method.instructions.add(assigned);
        method.instructions.add(new VarInsnNode(ALOAD, 1));
        method.instructions.add(new JumpInsnNode(IFNULL, isNull));
        method.instructions.add(new InsnNode(ICONST_1));
        method.instructions.add(new InsnNode(IRETURN));
        method.instructions.add(isNull);
        method.instructions.add(new InsnNode(ICONST_0));
        method.instructions.add(new InsnNode(IRETURN));
        method.maxLocals = 2;
        method.maxStack = 1;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(owner.name, "pool", "[Ljava/lang/String;", new String[]{"ok"});

        assertEquals(0, new ZkmFlowTransformer().transform(context));
        assertEquals(1, countLocalLoads(method, ALOAD, 1));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    private static ClassNode ownerWithPool() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/Flow";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC | ACC_FINAL,
                "pool", "[Ljava/lang/String;", null, null));
        return owner;
    }

    private static int countLocalLoads(MethodNode method, int opcode, int slot) {
        int count = 0;
        for (org.objectweb.asm.tree.AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof VarInsnNode var && var.getOpcode() == opcode && var.var == slot) {
                count++;
            }
        }
        return count;
    }
}
