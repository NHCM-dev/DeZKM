package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.TransformContext;
import dev.nhcm.util.AsmHelper;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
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
import org.objectweb.asm.tree.TableSwitchInsnNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import javax.crypto.Cipher;
import javax.crypto.spec.IvParameterSpec;
import javax.crypto.spec.SecretKeySpec;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.List;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ZkmStringTransformerTest implements Opcodes {
    @Test
    void completesOnlyEnumPoolsWhoseDecodedPrefixMatchesFieldNames() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC | ACC_FINAL | ACC_ENUM;
        owner.name = "test/Status";
        owner.superName = "java/lang/Enum";
        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        addEnumConstant(clinit, owner.name, "SUCCESS", 2, 0);
        addEnumConstant(clinit, owner.name, "ERROR", 1, 1);
        addEnumConstant(clinit, owner.name, "WARNING", 3, 2);
        addEnumConstant(clinit, owner.name, "INFO", 0, 3);
        clinit.instructions.add(new InsnNode(RETURN));

        List<String> partial = new ArrayList<>(List.of("INFO", "ERROR", "SUCCESS"));
        assertTrue(ZkmStringTransformer.completeEnumNamePool(owner, clinit, partial, 4));
        assertEquals(List.of("INFO", "ERROR", "SUCCESS", "WARNING"), partial);

        List<String> mismatch = new ArrayList<>(List.of("info", "ERROR", "SUCCESS"));
        assertFalse(ZkmStringTransformer.completeEnumNamePool(owner, clinit, mismatch, 4));
        assertEquals(3, mismatch.size());
    }

    private static void addEnumConstant(MethodNode clinit,
                                        String owner,
                                        String field,
                                        int poolIndex,
                                        int ordinal) {
        clinit.instructions.add(new TypeInsnNode(NEW, owner));
        clinit.instructions.add(new InsnNode(DUP));
        clinit.instructions.add(new VarInsnNode(ALOAD, 8));
        clinit.instructions.add(AsmHelper.pushConstant(poolIndex));
        clinit.instructions.add(new InsnNode(AALOAD));
        clinit.instructions.add(AsmHelper.pushConstant(ordinal));
        clinit.instructions.add(new MethodInsnNode(INVOKESPECIAL,
                owner, "<init>", "(Ljava/lang/String;I)V", false));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC, owner, field, "L" + owner + ";"));
    }

    @Test
    void resolvesLegacyIntIntLargeSwitchDecryptor() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/LegacyStrings";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC,
                "encrypted", "[Ljava/lang/String;", null, null));

        MethodNode decrypt = new MethodNode(ACC_PRIVATE | ACC_STATIC,
                "decrypt", "(II)Ljava/lang/String;", null, null);
        decrypt.instructions.add(new VarInsnNode(ILOAD, 0));
        decrypt.instructions.add(new InsnNode(ICONST_0));
        decrypt.instructions.add(new InsnNode(IXOR));
        decrypt.instructions.add(new VarInsnNode(ISTORE, 2));
        decrypt.instructions.add(new FieldInsnNode(GETSTATIC,
                owner.name, "encrypted", "[Ljava/lang/String;"));
        decrypt.instructions.add(new VarInsnNode(ILOAD, 2));
        decrypt.instructions.add(new InsnNode(AALOAD));
        decrypt.instructions.add(new MethodInsnNode(INVOKEVIRTUAL,
                "java/lang/String", "toCharArray", "()[C", false));
        decrypt.instructions.add(new VarInsnNode(ASTORE, 3));
        decrypt.instructions.add(new VarInsnNode(ILOAD, 0));

        LabelNode fallback = new LabelNode();
        LabelNode end = new LabelNode();
        LabelNode[] labels = new LabelNode[128];
        for (int i = 0; i < labels.length; i++) {
            labels[i] = new LabelNode();
        }
        decrypt.instructions.add(new TableSwitchInsnNode(0, labels.length - 1, fallback, labels));
        for (LabelNode label : labels) {
            decrypt.instructions.add(label);
            decrypt.instructions.add(new InsnNode(ICONST_0));
            decrypt.instructions.add(new JumpInsnNode(GOTO, end));
        }
        decrypt.instructions.add(fallback);
        decrypt.instructions.add(new InsnNode(ICONST_0));
        decrypt.instructions.add(end);
        decrypt.instructions.add(new InsnNode(POP));
        decrypt.instructions.add(new InsnNode(ACONST_NULL));
        decrypt.instructions.add(new InsnNode(ARETURN));
        decrypt.maxLocals = 4;
        decrypt.maxStack = 2;
        owner.methods.add(decrypt);

        MethodNode caller = new MethodNode(ACC_PUBLIC | ACC_STATIC,
                "value", "()Ljava/lang/String;", null, null);
        caller.instructions.add(new InsnNode(ICONST_0));
        caller.instructions.add(new IntInsnNode(BIPUSH, 7));
        caller.instructions.add(new MethodInsnNode(INVOKESTATIC,
                owner.name, "decrypt", "(II)Ljava/lang/String;", false));
        caller.instructions.add(new InsnNode(ARETURN));
        caller.maxStack = 2;
        owner.methods.add(caller);

        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(owner.name, "encrypted", "[Ljava/lang/String;",
                new String[]{encrypt("hello", 7)});

        assertTrue(new ZkmStringTransformer().transform(context) > 0);
        assertFalse(hasCall(caller, owner.name, "decrypt", "(II)Ljava/lang/String;"));
        assertTrue(hasString(caller, "hello"));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void detectsOptionalInlineXorKeyFromTheCharacterDataPath() {
        List<AbstractInsnNode> withoutOptionalKey = List.of(
                new LdcInsnNode("encrypted"),
                new InsnNode(CALOAD),
                new InsnNode(ICONST_1),
                new InsnNode(IXOR),
                new InsnNode(I2C),
                new InsnNode(CASTORE));
        assertEquals(0, ZkmStringTransformer.findInlineXorKey(withoutOptionalKey, 0));

        List<AbstractInsnNode> withOptionalKey = List.of(
                new LdcInsnNode("encrypted"),
                new InsnNode(CALOAD),
                new InsnNode(ICONST_1),
                new InsnNode(IXOR),
                new IntInsnNode(BIPUSH, 37),
                new InsnNode(IXOR),
                new InsnNode(I2C),
                new InsnNode(CASTORE));
        assertEquals(37, ZkmStringTransformer.findInlineXorKey(withOptionalKey, 0));
    }

    @Test
    void extractsDesStringPoolThatUsesALegacyJsrDecryptSubroutine() throws Exception {
        long key = 0x1020304050607080L;
        ClassNode owner = new ClassNode();
        owner.version = V1_5;
        owner.access = ACC_PUBLIC;
        owner.name = "test/LegacyDesPool";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC | ACC_FINAL,
                "encrypted", "[Ljava/lang/String;", null, null));

        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        LabelNode decrypt = new LabelNode();
        LabelNode end = new LabelNode();
        clinit.instructions.add(new LdcInsnNode(key));
        clinit.instructions.add(new VarInsnNode(LSTORE, 11));
        clinit.instructions.add(new VarInsnNode(LLOAD, 11));
        clinit.instructions.add(new InsnNode(POP2));
        clinit.instructions.add(new InsnNode(ICONST_2));
        clinit.instructions.add(new TypeInsnNode(ANEWARRAY, "java/lang/String"));
        clinit.instructions.add(new VarInsnNode(ASTORE, 7));
        addJsrEncryptedBlob(clinit, encryptDes("first", key), decrypt);
        addJsrEncryptedBlob(clinit, encryptDes("second", key), decrypt);
        clinit.instructions.add(new VarInsnNode(ALOAD, 7));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC,
                owner.name, "encrypted", "[Ljava/lang/String;"));
        clinit.instructions.add(new JumpInsnNode(GOTO, end));
        clinit.instructions.add(decrypt);
        clinit.instructions.add(new VarInsnNode(ASTORE, 8));
        clinit.instructions.add(new InsnNode(ACONST_NULL));
        clinit.instructions.add(new InsnNode(ACONST_NULL));
        clinit.instructions.add(new MethodInsnNode(INVOKEVIRTUAL,
                "javax/crypto/Cipher", "doFinal", "([B)[B", false));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new VarInsnNode(RET, 8));
        clinit.instructions.add(end);
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxLocals = 13;
        clinit.maxStack = 3;
        owner.methods.add(clinit);

        TransformContext context = TransformerTestSupport.context(owner);

        assertTrue(new ZkmStringTransformer().transform(context) > 0);
        String[] pool = (String[]) context.knownValues()
                .getStatic(owner.name, "encrypted", "[Ljava/lang/String;")
                .orElseThrow();
        assertEquals(List.of("first", "second"), List.of(pool));
    }

    private static void addJsrEncryptedBlob(MethodNode method, String encrypted, LabelNode decrypt) {
        method.instructions.add(new LdcInsnNode(encrypted));
        method.instructions.add(AsmHelper.pushConstant(encrypted.length()));
        method.instructions.add(new VarInsnNode(ISTORE, 3));
        method.instructions.add(new JumpInsnNode(JSR, decrypt));
        method.instructions.add(new InsnNode(POP));
    }

    private static String encryptDes(String value, long key) throws Exception {
        Cipher cipher = Cipher.getInstance("DES/CBC/PKCS5Padding");
        cipher.init(Cipher.ENCRYPT_MODE,
                new SecretKeySpec(longBytes(key), "DES"),
                new IvParameterSpec(new byte[8]));
        return new String(cipher.doFinal(value.getBytes(StandardCharsets.UTF_8)),
                StandardCharsets.ISO_8859_1);
    }

    private static byte[] longBytes(long value) {
        byte[] bytes = new byte[8];
        for (int index = 0; index < bytes.length; index++) {
            bytes[index] = (byte) (value >>> (56 - index * 8));
        }
        return bytes;
    }

    private static String encrypt(String value, int initialKey) {
        char[] chars = value.toCharArray();
        int key = initialKey & 0xFF;
        for (int i = 0; i < chars.length; i++) {
            char plain = chars[i];
            chars[i] = (char) (plain ^ key);
            key = ((key >>> 3 | key << 5) ^ plain) & 0xFF;
        }
        return new String(chars);
    }

    private static boolean hasCall(MethodNode method, String owner, String name, String desc) {
        for (AbstractInsnNode instruction : method.instructions.toArray()) {
            if (instruction instanceof MethodInsnNode call
                    && call.owner.equals(owner) && call.name.equals(name) && call.desc.equals(desc)) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasString(MethodNode method, String value) {
        for (AbstractInsnNode instruction : method.instructions.toArray()) {
            if (instruction instanceof LdcInsnNode ldc && value.equals(ldc.cst)) {
                return true;
            }
        }
        return false;
    }
}
