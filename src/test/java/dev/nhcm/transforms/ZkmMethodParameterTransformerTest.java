package dev.nhcm.transforms;

import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.IntInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ZkmMethodParameterTransformerTest implements Opcodes {
    @Test
    void doesNotInlineParametersOfExternallyCallableMethods() {
        ClassNode owner = owner();
        MethodNode target = keyMethod(ACC_PUBLIC | ACC_STATIC, "publicKey");
        owner.methods.add(target);
        owner.methods.add(caller("publicKey"));

        TransformContext context = TransformerTestSupport.context(owner);
        new ZkmMethodParameterTransformer().transform(context);

        assertTrue(hasParameterLoad(target));
    }

    @Test
    void inlinesAProvenPrivateZkmKeyParameter() {
        ClassNode owner = owner();
        MethodNode target = keyMethod(ACC_PRIVATE | ACC_STATIC, "privateKey");
        owner.methods.add(target);
        owner.methods.add(caller("privateKey"));

        TransformContext context = TransformerTestSupport.context(owner);
        assertTrue(new ZkmMethodParameterTransformer().transform(context) > 0);

        assertFalse(hasParameterLoad(target));
    }

    private static ClassNode owner() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/ParameterBoundary";
        owner.superName = "java/lang/Object";
        return owner;
    }

    private static MethodNode keyMethod(int access, String name) {
        MethodNode method = new MethodNode(access, name, "(I)I", null, null);
        method.instructions.add(new VarInsnNode(ILOAD, 0));
        method.instructions.add(new InsnNode(ICONST_3));
        method.instructions.add(new InsnNode(IXOR));
        method.instructions.add(new InsnNode(IRETURN));
        method.maxLocals = 1;
        method.maxStack = 2;
        return method;
    }

    private static MethodNode caller(String targetName) {
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "call" + targetName, "()I", null, null);
        method.instructions.add(new IntInsnNode(BIPUSH, 7));
        method.instructions.add(new MethodInsnNode(INVOKESTATIC, "test/ParameterBoundary", targetName, "(I)I", false));
        method.instructions.add(new InsnNode(IRETURN));
        method.maxLocals = 0;
        method.maxStack = 1;
        return method;
    }

    private static boolean hasParameterLoad(MethodNode method) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof VarInsnNode load && load.getOpcode() == ILOAD && load.var == 0) {
                return true;
            }
        }
        return false;
    }
}
