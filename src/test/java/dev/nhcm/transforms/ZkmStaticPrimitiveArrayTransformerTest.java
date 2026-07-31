package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.IntInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;

import static org.junit.jupiter.api.Assertions.assertArrayEquals;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ZkmStaticPrimitiveArrayTransformerTest implements Opcodes {
    @Test
    void materializesAWhitelistedPrimitiveArrayInitializer() {
        ClassNode owner = primitiveArrayClass("test/PureDesArray", false);
        TransformContext context = TransformerTestSupport.context(owner);

        assertEquals(1, new ZkmStaticPrimitiveArrayTransformer().transform(context));
        assertArrayEquals(new int[]{0, 180, 178},
                (int[]) context.knownValues()
                        .getStatic(owner.name, "values", "[I")
                        .orElseThrow());
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
        assertFalse(hasCryptoCall(owner.methods.get(0)));
    }

    @Test
    void rejectsAnInitializerWithABusinessCall() {
        ClassNode owner = primitiveArrayClass("test/ImpureDesArray", true);
        MethodNode clinit = owner.methods.get(0);
        TransformContext context = TransformerTestSupport.context(owner);

        assertEquals(0, new ZkmStaticPrimitiveArrayTransformer().transform(context));
        assertTrue(owner.methods.contains(clinit));
        assertTrue(hasCryptoCall(clinit));
    }

    private static ClassNode primitiveArrayClass(String name, boolean businessCall) {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC | ACC_SUPER;
        owner.name = name;
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(
                ACC_PRIVATE | ACC_STATIC | ACC_FINAL,
                "values", "[I", null, null));

        LabelNode literal = new LabelNode();
        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        clinit.instructions.add(new InsnNode(ICONST_0));
        clinit.instructions.add(new JumpInsnNode(IFEQ, literal));
        clinit.instructions.add(new LdcInsnNode("DES/CBC/NoPadding"));
        clinit.instructions.add(new MethodInsnNode(
                INVOKESTATIC, "javax/crypto/Cipher", "getInstance",
                "(Ljava/lang/String;)Ljavax/crypto/Cipher;", false));
        clinit.instructions.add(new InsnNode(ICONST_0));
        clinit.instructions.add(new IntInsnNode(NEWARRAY, T_BYTE));
        clinit.instructions.add(new MethodInsnNode(
                INVOKEVIRTUAL, "javax/crypto/Cipher", "doFinal", "([B)[B", false));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(literal);
        if (businessCall) {
            clinit.instructions.add(new MethodInsnNode(
                    INVOKESTATIC, "java/lang/System", "currentTimeMillis", "()J", false));
            clinit.instructions.add(new InsnNode(POP2));
        }
        clinit.instructions.add(new InsnNode(ICONST_3));
        clinit.instructions.add(new IntInsnNode(NEWARRAY, T_INT));
        clinit.instructions.add(new InsnNode(DUP));
        clinit.instructions.add(new InsnNode(ICONST_1));
        clinit.instructions.add(new IntInsnNode(SIPUSH, 180));
        clinit.instructions.add(new InsnNode(IASTORE));
        clinit.instructions.add(new InsnNode(DUP));
        clinit.instructions.add(new InsnNode(ICONST_2));
        clinit.instructions.add(new IntInsnNode(SIPUSH, 178));
        clinit.instructions.add(new InsnNode(IASTORE));
        clinit.instructions.add(new FieldInsnNode(
                PUTSTATIC, owner.name, "values", "[I"));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxLocals = 0;
        clinit.maxStack = 3;
        owner.methods.add(clinit);
        return owner;
    }

    private static boolean hasCryptoCall(MethodNode method) {
        for (org.objectweb.asm.tree.AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof MethodInsnNode call
                    && call.owner.startsWith("javax/crypto/")) {
                return true;
            }
        }
        return false;
    }
}
