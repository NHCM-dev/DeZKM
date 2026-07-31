package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.TransformContext;
import dev.nhcm.util.ZkmAlgorithms;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.IntInsnNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ZkmStaticScalarTailTransformerTest implements Opcodes {
    @Test
    void staticallyDecodesDesLongTail() throws Exception {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC | ACC_SUPER;
        owner.name = "test/DesScalarTail";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(
                ACC_PRIVATE | ACC_STATIC | ACC_FINAL, "key", "J", null, null));

        long desKey = 0x4453_2178_09ABL;
        long encrypted = 0x4535_6712_0912_3411L;
        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        clinit.instructions.add(new LdcInsnNode("DES/CBC/NoPadding"));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new LdcInsnNode(desKey));
        clinit.instructions.add(new InsnNode(POP2));
        clinit.instructions.add(new InsnNode(ACONST_NULL));
        clinit.instructions.add(new InsnNode(ICONST_2));
        clinit.instructions.add(new InsnNode(ACONST_NULL));
        clinit.instructions.add(new InsnNode(ACONST_NULL));
        clinit.instructions.add(new MethodInsnNode(INVOKEVIRTUAL, "javax/crypto/Cipher",
                "init",
                "(ILjava/security/Key;Ljava/security/spec/AlgorithmParameterSpec;)V",
                false));
        clinit.instructions.add(new LdcInsnNode(encrypted));
        clinit.instructions.add(new VarInsnNode(LSTORE, 0));
        clinit.instructions.add(new InsnNode(ACONST_NULL));
        clinit.instructions.add(new IntInsnNode(BIPUSH, 8));
        clinit.instructions.add(new IntInsnNode(NEWARRAY, T_BYTE));
        clinit.instructions.add(new MethodInsnNode(INVOKEVIRTUAL, "javax/crypto/Cipher",
                "doFinal", "([B)[B", false));
        clinit.instructions.add(new VarInsnNode(ASTORE, 2));
        for (int index = 0; index < 8; index++) {
            clinit.instructions.add(new VarInsnNode(ALOAD, 2));
            clinit.instructions.add(new IntInsnNode(BIPUSH, index));
            clinit.instructions.add(new InsnNode(BALOAD));
            clinit.instructions.add(new InsnNode(I2L));
            clinit.instructions.add(new LdcInsnNode(255L));
            clinit.instructions.add(new InsnNode(LAND));
            int shift = 56 - index * 8;
            if (shift > 0) {
                clinit.instructions.add(new IntInsnNode(BIPUSH, shift));
                clinit.instructions.add(new InsnNode(LSHL));
            }
            if (index > 0) {
                clinit.instructions.add(new InsnNode(LOR));
            }
        }
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC, owner.name, "key", "J"));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxLocals = 3;
        clinit.maxStack = 6;
        owner.methods.add(clinit);

        long expected = ZkmAlgorithms.bytesToLong(
                ZkmAlgorithms.decryptDesBytes(
                        ZkmAlgorithms.longToBytes(encrypted),
                        desKey,
                        "DES/CBC/NoPadding"),
                0);
        TransformContext context = TransformerTestSupport.context(owner);
        assertEquals(1, new ZkmStaticScalarTailTransformer().transform(context));
        assertEquals(expected,
                context.knownValues().getStatic(owner.name, "key", "J").orElseThrow());
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
        assertFalse(hasCryptoCall(clinit));
    }

    @Test
    void decodesLegacyLongStateMachineAndEnablesPoolRemoval() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC | ACC_SUPER;
        owner.name = "test/ScalarTail";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC | ACC_FINAL, "key", "J", null, null));

        long first = 0x7A12_3456_7890_1122L;
        long second = 0x7A12_3456_7890_1142L;
        LabelNode put = new LabelNode();
        LabelNode handler = new LabelNode();
        LabelNode done = new LabelNode();
        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        clinit.instructions.add(new InsnNode(ICONST_1));
        clinit.instructions.add(new TypeInsnNode(ANEWARRAY, "java/lang/String"));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new LdcInsnNode("encrypted"));
        clinit.instructions.add(new MethodInsnNode(INVOKEVIRTUAL,
                "java/lang/String", "toCharArray", "()[C", false));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new LdcInsnNode(first));
        clinit.instructions.add(new VarInsnNode(LSTORE, 0));
        clinit.instructions.add(new LdcInsnNode(second));
        clinit.instructions.add(new InsnNode(ICONST_M1));
        clinit.instructions.add(new JumpInsnNode(GOTO, handler));
        clinit.instructions.add(put);
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC, owner.name, "key", "J"));
        clinit.instructions.add(new JumpInsnNode(GOTO, done));
        clinit.instructions.add(handler);
        clinit.instructions.add(new InsnNode(DUP_X2));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new LdcInsnNode(first));
        clinit.instructions.add(new InsnNode(LXOR));
        clinit.instructions.add(new InsnNode(DUP2_X1));
        clinit.instructions.add(new InsnNode(POP2));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new JumpInsnNode(GOTO, put));
        clinit.instructions.add(done);
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxLocals = 2;
        clinit.maxStack = 5;
        owner.methods.add(clinit);

        TransformContext context = TransformerTestSupport.context(owner);
        assertEquals(1, new ZkmStaticScalarTailTransformer().transform(context));
        assertEquals(first ^ second, context.knownValues().getStatic(owner.name, "key", "J").orElseThrow());
        assertTrue(BytecodeValidator.validate(owner).isEmpty());

        new StaticConstantPromoteTransformer().transform(context);
        new ZkmStaticTailPruneTransformer().transform(context);
        assertFalse(owner.methods.contains(clinit));
        assertEquals(first ^ second, owner.fields.get(0).value);
    }

    private static boolean hasCryptoCall(MethodNode method) {
        for (org.objectweb.asm.tree.AbstractInsnNode instruction
                : method.instructions.toArray()) {
            if (instruction instanceof MethodInsnNode call
                    && call.owner.startsWith("javax/crypto/")) {
                return true;
            }
        }
        return false;
    }
}
