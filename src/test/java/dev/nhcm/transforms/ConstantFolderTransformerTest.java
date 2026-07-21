package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.MethodNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ConstantFolderTransformerTest implements Opcodes {
    @Test
    void intToFloatStaysAFloatConstant() {
        ClassNode owner = owner();
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "value", "()F", null, null);
        method.instructions.add(new InsnNode(ICONST_1));
        method.instructions.add(new InsnNode(I2F));
        method.instructions.add(new InsnNode(FRETURN));
        method.maxStack = 1;
        owner.methods.add(method);
        TransformContext context = TransformerTestSupport.context(owner);

        assertEquals(1, new ConstantFolderTransformer().transform(context));
        AbstractInsnNode value = method.instructions.getFirst();
        assertTrue(value.getOpcode() == FCONST_1
                || value instanceof LdcInsnNode ldc && ldc.cst instanceof Float);
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void longToFloatStaysAFloatConstant() {
        ClassNode owner = owner();
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "value", "()F", null, null);
        method.instructions.add(new LdcInsnNode(7L));
        method.instructions.add(new InsnNode(L2F));
        method.instructions.add(new InsnNode(FRETURN));
        method.maxStack = 2;
        owner.methods.add(method);
        TransformContext context = TransformerTestSupport.context(owner);

        assertEquals(1, new ConstantFolderTransformer().transform(context));
        LdcInsnNode value = assertInstanceOf(LdcInsnNode.class, method.instructions.getFirst());
        assertInstanceOf(Float.class, value.cst);
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void doesNotFoldAcrossAControlFlowLabel() {
        ClassNode owner = owner();
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "value", "()I", null, null);
        LabelNode incoming = new LabelNode();
        method.instructions.add(new InsnNode(ICONST_1));
        method.instructions.add(incoming);
        method.instructions.add(new InsnNode(ICONST_2));
        method.instructions.add(new InsnNode(IADD));
        method.instructions.add(new InsnNode(IRETURN));
        method.maxStack = 2;
        owner.methods.add(method);
        TransformContext context = TransformerTestSupport.context(owner);

        assertEquals(0, new ConstantFolderTransformer().transform(context));
        assertEquals(IADD, method.instructions.get(3).getOpcode());
    }

    private static ClassNode owner() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/Constants";
        owner.superName = "java/lang/Object";
        return owner;
    }
}
