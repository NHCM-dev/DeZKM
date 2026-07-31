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
import org.objectweb.asm.tree.IntInsnNode;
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

class StaticInitializerRebuildTransformerTest implements Opcodes {
    @Test
    void retainsSecurityCallsWithGlobalSideEffects() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/SecurityInitializer";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC, "value", "I", null, null));

        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        clinit.instructions.add(new LdcInsnNode("test.property"));
        clinit.instructions.add(new LdcInsnNode("enabled"));
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC, "java/security/Security",
                "setProperty", "(Ljava/lang/String;Ljava/lang/String;)V", false));
        clinit.instructions.add(new InsnNode(ICONST_1));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC, owner.name, "value", "I"));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxLocals = 0;
        clinit.maxStack = 2;
        owner.methods.add(clinit);

        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(owner.name, "value", "I", 1);

        assertEquals(0, new StaticInitializerRebuildTransformer().transform(context));
        assertTrue(hasSecurityCall(clinit));
    }

    @Test
    void rebuildsProvenZkmStringAndLongPoolsAsLiteralArrays() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/ZkmPools";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC, "strings",
                "[Ljava/lang/String;", null, null));
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC, "longs", "[J", null, null));
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC, "cache",
                "Ljava/util/Map;", null, null));
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC, "empty",
                "[Ljava/lang/String;", null, null));

        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        clinit.instructions.add(new LdcInsnNode("DES/CBC/NoPadding"));
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC, "javax/crypto/Cipher",
                "getInstance", "(Ljava/lang/String;)Ljavax/crypto/Cipher;", false));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new InsnNode(ICONST_0));
        clinit.instructions.add(new TypeInsnNode(ANEWARRAY, "java/lang/String"));
        clinit.instructions.add(new FieldInsnNode(
                PUTSTATIC, owner.name, "strings", "[Ljava/lang/String;"));
        clinit.instructions.add(new InsnNode(ICONST_0));
        clinit.instructions.add(new IntInsnNode(NEWARRAY, T_LONG));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC, owner.name, "longs", "[J"));
        clinit.instructions.add(new TypeInsnNode(NEW, "java/util/HashMap"));
        clinit.instructions.add(new InsnNode(DUP));
        clinit.instructions.add(new IntInsnNode(BIPUSH, 13));
        clinit.instructions.add(new MethodInsnNode(
                INVOKESPECIAL, "java/util/HashMap", "<init>", "(I)V", false));
        clinit.instructions.add(new FieldInsnNode(
                PUTSTATIC, owner.name, "cache", "Ljava/util/Map;"));
        clinit.instructions.add(new InsnNode(ICONST_4));
        clinit.instructions.add(new TypeInsnNode(ANEWARRAY, "java/lang/String"));
        clinit.instructions.add(new TypeInsnNode(NEW, "java/util/HashMap"));
        clinit.instructions.add(new InsnNode(DUP));
        clinit.instructions.add(new IntInsnNode(BIPUSH, 13));
        clinit.instructions.add(new MethodInsnNode(
                INVOKESPECIAL, "java/util/HashMap", "<init>", "(I)V", false));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name,
                "setEmpty", "([Ljava/lang/String;)V", false));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxStack = 4;
        owner.methods.add(clinit);

        MethodNode setter = new MethodNode(
                ACC_PRIVATE | ACC_STATIC, "setEmpty", "([Ljava/lang/String;)V", null, null);
        setter.instructions.add(new org.objectweb.asm.tree.VarInsnNode(ALOAD, 0));
        setter.instructions.add(new FieldInsnNode(
                PUTSTATIC, owner.name, "empty", "[Ljava/lang/String;"));
        setter.instructions.add(new InsnNode(RETURN));
        setter.maxLocals = 1;
        setter.maxStack = 1;
        owner.methods.add(setter);

        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(owner.name, "strings", "[Ljava/lang/String;",
                new String[]{"encrypted", null, ""});
        context.knownValues().putStatic(owner.name, "longs", "[J",
                new long[]{1L, 0L, Long.MIN_VALUE});
        context.markZkmArtifactField(owner.name, "strings", "[Ljava/lang/String;");
        context.markZkmArtifactField(owner.name, "longs", "[J");
        context.markZkmArtifactField(owner.name, "cache", "Ljava/util/Map;");

        StaticInitializerRebuildTransformer transformer = new StaticInitializerRebuildTransformer();
        assertEquals(1, transformer.transform(context));
        assertFalse(hasCipherCall(clinit));
        assertTrue(hasHashMapConstructor(clinit));
        assertTrue(hasOpcode(clinit, ANEWARRAY));
        assertTrue(hasOpcode(clinit, NEWARRAY));
        assertTrue(hasOpcode(clinit, AASTORE));
        assertTrue(hasOpcode(clinit, LASTORE));
        assertTrue(context.isZkmArtifactField(owner.name, "empty", "[Ljava/lang/String;"));
        java.util.List<BytecodeValidator.Issue> issues = BytecodeValidator.validate(owner);
        assertTrue(issues.isEmpty(), issues.toString());
        assertEquals(0, transformer.transform(context));
    }

    @Test
    void rebuildsOnlyZkmPoolPrefixAndPreservesBusinessInitializer() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/PartialPools";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(
                ACC_PRIVATE | ACC_STATIC, "strings", "[Ljava/lang/String;", null, null));
        owner.fields.add(new FieldNode(
                ACC_PRIVATE | ACC_STATIC, "business", "Ljava/lang/String;", null, null));

        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        clinit.instructions.add(new LdcInsnNode(0x1234_5678_9ABCL));
        clinit.instructions.add(new VarInsnNode(LSTORE, 0));
        clinit.instructions.add(new LdcInsnNode("DES/CBC/NoPadding"));
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC, "javax/crypto/Cipher",
                "getInstance", "(Ljava/lang/String;)Ljavax/crypto/Cipher;", false));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new InsnNode(ICONST_0));
        clinit.instructions.add(new TypeInsnNode(ANEWARRAY, "java/lang/String"));
        clinit.instructions.add(new FieldInsnNode(
                PUTSTATIC, owner.name, "strings", "[Ljava/lang/String;"));

        LabelNode decryptTail = new LabelNode();
        LabelNode businessStart = new LabelNode();
        clinit.instructions.add(new JumpInsnNode(GOTO, businessStart));
        clinit.instructions.add(decryptTail);
        clinit.instructions.add(new InsnNode(ICONST_0));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new JumpInsnNode(GOTO, decryptTail));
        clinit.instructions.add(businessStart);
        clinit.instructions.add(new VarInsnNode(LLOAD, 0));
        clinit.instructions.add(new MethodInsnNode(
                INVOKESTATIC, "java/lang/String", "valueOf", "(J)Ljava/lang/String;", false));
        clinit.instructions.add(new FieldInsnNode(
                PUTSTATIC, owner.name, "business", "Ljava/lang/String;"));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxLocals = 2;
        clinit.maxStack = 2;
        owner.methods.add(clinit);

        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(
                owner.name, "strings", "[Ljava/lang/String;", new String[]{"plain"});
        context.markZkmArtifactField(owner.name, "strings", "[Ljava/lang/String;");

        assertEquals(1, new StaticInitializerRebuildTransformer().transform(context));
        MethodNode rebuilt = owner.methods.stream()
                .filter(method -> method.name.equals("<clinit>"))
                .findFirst()
                .orElseThrow();
        assertFalse(hasCipherCall(rebuilt));
        assertTrue(hasStringValueOfLong(rebuilt));
        assertFalse(hasOpcode(rebuilt, LLOAD));
        assertTrue(hasLongConstant(rebuilt, 0x1234_5678_9ABCL));
        java.util.List<BytecodeValidator.Issue> issues = BytecodeValidator.validate(owner);
        assertTrue(issues.isEmpty(), issues.toString());
    }

    private static boolean hasSecurityCall(MethodNode method) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof MethodInsnNode call
                    && call.owner.equals("java/security/Security")
                    && call.name.equals("setProperty")) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasCipherCall(MethodNode method) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof MethodInsnNode call
                    && call.owner.equals("javax/crypto/Cipher")) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasHashMapConstructor(MethodNode method) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof MethodInsnNode call
                    && call.owner.equals("java/util/HashMap")
                    && call.name.equals("<init>")
                    && call.desc.equals("(I)V")) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasStringValueOfLong(MethodNode method) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof MethodInsnNode call
                    && call.owner.equals("java/lang/String")
                    && call.name.equals("valueOf")
                    && call.desc.equals("(J)Ljava/lang/String;")) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasLongConstant(MethodNode method, long value) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof LdcInsnNode ldc
                    && ldc.cst instanceof Long number
                    && number == value) {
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
