package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.TransformContext;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ZkmAlgorithms;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import javax.crypto.Cipher;
import javax.crypto.SecretKeyFactory;
import javax.crypto.spec.DESKeySpec;
import javax.crypto.spec.IvParameterSpec;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ZkmEnhancedIndyTransformerTest implements Opcodes {
    private static final long KEY = 0x1234_5678_9ABC_DEF0L;
    private static final long MASK = 32767L;
    private static final int SALT = 30777;

    @Test
    void restoresDirectPrimitiveDesCallAndPreservesArgumentEvaluation() throws Exception {
        ClassNode owner = owner();
        MethodNode caller = new MethodNode(ACC_PUBLIC | ACC_STATIC, "value", "()I", null, null);
        int encodedIndex = (int) (KEY & MASK) ^ SALT;
        caller.instructions.add(AsmHelper.pushConstant(encodedIndex));
        caller.instructions.add(new LdcInsnNode(KEY));
        caller.instructions.add(new MethodInsnNode(
                INVOKESTATIC, owner.name, "decrypt", "(IJ)I", false));
        caller.instructions.add(new InsnNode(IRETURN));
        caller.maxLocals = 0;
        caller.maxStack = 3;
        owner.methods.add(caller);

        int expected = 0x7654_3210;
        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(owner.name, "pool", "[J",
                new long[]{encryptLong(expected, KEY)});

        assertEquals(1, new ZkmEnhancedIndyTransformer().transform(context));
        assertFalse(hasCall(caller, owner.name, "decrypt", "(IJ)I"));
        assertTrue(hasInt(caller, expected));
        assertTrue(hasOpcode(caller, POP2));
        assertTrue(hasOpcode(caller, POP));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void retainsDirectPrimitiveDesCallWhenKeyComesFromAParameter() throws Exception {
        ClassNode owner = owner();
        MethodNode caller = new MethodNode(ACC_PUBLIC | ACC_STATIC, "value", "(J)I", null, null);
        int encodedIndex = (int) (KEY & MASK) ^ SALT;
        caller.instructions.add(AsmHelper.pushConstant(encodedIndex));
        caller.instructions.add(new VarInsnNode(LLOAD, 0));
        caller.instructions.add(new MethodInsnNode(
                INVOKESTATIC, owner.name, "decrypt", "(IJ)I", false));
        caller.instructions.add(new InsnNode(IRETURN));
        caller.maxLocals = 2;
        caller.maxStack = 3;
        owner.methods.add(caller);

        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(owner.name, "pool", "[J",
                new long[]{encryptLong(7L, KEY)});

        assertEquals(0, new ZkmEnhancedIndyTransformer().transform(context));
        assertTrue(hasCall(caller, owner.name, "decrypt", "(IJ)I"));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void restoresAStackArgumentAcrossAnInterveningCall() throws Exception {
        ClassNode owner = owner();
        MethodNode caller = new MethodNode(ACC_PUBLIC | ACC_STATIC, "value", "()I", null, null);
        caller.instructions.add(AsmHelper.pushConstant((int) (KEY & MASK) ^ SALT));
        caller.instructions.add(new MethodInsnNode(INVOKESTATIC, "java/lang/System", "nanoTime", "()J", false));
        caller.instructions.add(new InsnNode(POP2));
        caller.instructions.add(new LdcInsnNode(KEY));
        caller.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, "decrypt", "(IJ)I", false));
        caller.instructions.add(new InsnNode(IRETURN));
        caller.maxStack = 3;
        owner.methods.add(caller);
        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(owner.name, "pool", "[J", new long[]{encryptLong(913, KEY)});

        assertEquals(1, new ZkmEnhancedIndyTransformer().transform(context));
        assertTrue(hasCall(caller, "java/lang/System", "nanoTime", "()J"));
        assertTrue(hasInt(caller, 913));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void retainsCallsWhenDifferentKeysReachTheSameInstruction() throws Exception {
        ClassNode owner = owner();
        MethodNode caller = new MethodNode(ACC_PUBLIC | ACC_STATIC, "value", "(Z)I", null, null);
        LabelNode second = new LabelNode();
        LabelNode join = new LabelNode();
        caller.instructions.add(AsmHelper.pushConstant((int) (KEY & MASK) ^ SALT));
        caller.instructions.add(new VarInsnNode(ILOAD, 0));
        caller.instructions.add(new JumpInsnNode(IFEQ, second));
        caller.instructions.add(new LdcInsnNode(KEY));
        caller.instructions.add(new JumpInsnNode(GOTO, join));
        caller.instructions.add(second);
        caller.instructions.add(new LdcInsnNode(KEY ^ 1L));
        caller.instructions.add(join);
        caller.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, "decrypt", "(IJ)I", false));
        caller.instructions.add(new InsnNode(IRETURN));
        caller.maxLocals = 1;
        caller.maxStack = 3;
        owner.methods.add(caller);
        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(owner.name, "pool", "[J", new long[]{encryptLong(913, KEY)});

        assertEquals(0, new ZkmEnhancedIndyTransformer().transform(context));
        assertTrue(hasCall(caller, owner.name, "decrypt", "(IJ)I"));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void restoresDirectPrimitiveDesCallThroughMpcDerivedLocalXor() throws Exception {
        ClassNode owner = owner();
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC, "mpc", "J", null, null));
        MethodNode caller = new MethodNode(ACC_PUBLIC | ACC_STATIC, "value", "()I", null, null);
        long mpc = 0x2468_1357_0BAD_CAFEL;
        long localSalt = 0x1020_3040_5060_7080L;
        long siteSalt = KEY ^ mpc ^ localSalt;
        int encodedIndex = (int) (KEY & MASK) ^ SALT;
        caller.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "mpc", "J"));
        caller.instructions.add(new LdcInsnNode(localSalt));
        caller.instructions.add(new InsnNode(LXOR));
        caller.instructions.add(new VarInsnNode(LSTORE, 0));
        caller.instructions.add(AsmHelper.pushConstant(encodedIndex));
        caller.instructions.add(new LdcInsnNode(siteSalt));
        caller.instructions.add(new VarInsnNode(LLOAD, 0));
        caller.instructions.add(new InsnNode(LXOR));
        caller.instructions.add(new MethodInsnNode(
                INVOKESTATIC, owner.name, "decrypt", "(IJ)I", false));
        caller.instructions.add(new InsnNode(IRETURN));
        caller.maxLocals = 2;
        caller.maxStack = 4;
        owner.methods.add(caller);

        int expected = 913;
        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(owner.name, "mpc", "J", mpc);
        context.knownValues().putStatic(owner.name, "pool", "[J",
                new long[]{encryptLong(expected, KEY)});

        assertEquals(1, new ZkmEnhancedIndyTransformer().transform(context));
        assertFalse(hasCall(caller, owner.name, "decrypt", "(IJ)I"));
        assertTrue(hasInt(caller, expected));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    private static ClassNode owner() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/DirectPrimitive";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC, "pool", "[J", null, null));

        MethodNode decrypt = new MethodNode(ACC_PRIVATE | ACC_STATIC, "decrypt", "(IJ)I", null, null);
        decrypt.instructions.add(new VarInsnNode(ILOAD, 0));
        decrypt.instructions.add(new VarInsnNode(LLOAD, 1));
        decrypt.instructions.add(new LdcInsnNode(MASK));
        decrypt.instructions.add(new InsnNode(LAND));
        decrypt.instructions.add(new InsnNode(L2I));
        decrypt.instructions.add(new InsnNode(IXOR));
        decrypt.instructions.add(AsmHelper.pushConstant(SALT));
        decrypt.instructions.add(new InsnNode(IXOR));
        decrypt.instructions.add(new VarInsnNode(ISTORE, 3));
        decrypt.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "pool", "[J"));
        decrypt.instructions.add(new VarInsnNode(ILOAD, 3));
        decrypt.instructions.add(new InsnNode(LALOAD));
        decrypt.instructions.add(new InsnNode(POP2));
        decrypt.instructions.add(new LdcInsnNode("DES/CBC/NoPadding"));
        decrypt.instructions.add(new InsnNode(POP));
        decrypt.instructions.add(new InsnNode(ICONST_0));
        decrypt.instructions.add(new InsnNode(IRETURN));
        decrypt.maxLocals = 4;
        decrypt.maxStack = 4;
        owner.methods.add(decrypt);
        return owner;
    }

    private static long encryptLong(long value, long key) throws Exception {
        Cipher cipher = Cipher.getInstance("DES/CBC/NoPadding");
        SecretKeyFactory factory = SecretKeyFactory.getInstance("DES");
        cipher.init(Cipher.ENCRYPT_MODE,
                factory.generateSecret(new DESKeySpec(ZkmAlgorithms.longToBytes(key))),
                new IvParameterSpec(new byte[8]));
        return ZkmAlgorithms.bytesToLong(cipher.doFinal(ZkmAlgorithms.longToBytes(value)), 0);
    }

    private static boolean hasCall(MethodNode method, String owner, String name, String desc) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof MethodInsnNode call
                    && call.owner.equals(owner)
                    && call.name.equals(name)
                    && call.desc.equals(desc)) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasInt(MethodNode method, int value) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (AsmHelper.intValue(insn).filter(candidate -> candidate == value).isPresent()) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasOpcode(MethodNode method, int opcode) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn.getOpcode() == opcode) {
                return true;
            }
        }
        return false;
    }
}
