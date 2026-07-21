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
import org.objectweb.asm.tree.TryCatchBlockNode;
import org.objectweb.asm.tree.VarInsnNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ZkmStaticTailPruneTransformerTest implements Opcodes {
    @Test
    void compactsPoolPrefixAndPreservesSimpleSetterState() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/ArrayTail";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC,
                "marker", "[Ljava/lang/Object;", null, null));
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC,
                "strings", "[Ljava/lang/String;", null, null));

        MethodNode setter = new MethodNode(ACC_PUBLIC | ACC_STATIC,
                "setMarker", "([Ljava/lang/Object;)V", null, null);
        setter.instructions.add(new VarInsnNode(ALOAD, 0));
        setter.instructions.add(new FieldInsnNode(PUTSTATIC,
                owner.name, "marker", "[Ljava/lang/Object;"));
        setter.instructions.add(new InsnNode(RETURN));
        setter.maxLocals = 1;
        setter.maxStack = 1;
        owner.methods.add(setter);

        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        clinit.instructions.add(new InsnNode(ICONST_1));
        clinit.instructions.add(new org.objectweb.asm.tree.TypeInsnNode(ANEWARRAY, "java/lang/String"));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new LdcInsnNode("encrypted"));
        clinit.instructions.add(new MethodInsnNode(INVOKEVIRTUAL,
                "java/lang/String", "toCharArray", "()[C", false));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new InsnNode(ICONST_3));
        clinit.instructions.add(new org.objectweb.asm.tree.TypeInsnNode(ANEWARRAY, "java/lang/Object"));
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC,
                owner.name, "setMarker", "([Ljava/lang/Object;)V", false));

        clinit.instructions.add(new InsnNode(ICONST_2));
        clinit.instructions.add(new org.objectweb.asm.tree.TypeInsnNode(ANEWARRAY, "java/lang/String"));
        clinit.instructions.add(new InsnNode(DUP));
        clinit.instructions.add(new InsnNode(ICONST_0));
        clinit.instructions.add(new LdcInsnNode("first"));
        clinit.instructions.add(new InsnNode(AASTORE));
        clinit.instructions.add(new InsnNode(DUP));
        clinit.instructions.add(new InsnNode(ICONST_1));
        clinit.instructions.add(new LdcInsnNode("second"));
        clinit.instructions.add(new InsnNode(AASTORE));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC,
                owner.name, "strings", "[Ljava/lang/String;"));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxStack = 4;
        owner.methods.add(clinit);

        TransformContext context = TransformerTestSupport.context(owner);

        assertEquals(1, new ZkmStaticTailPruneTransformer().transform(context));
        assertEquals(ICONST_3, clinit.instructions.getFirst().getOpcode());
        assertEquals(1, countCalls(clinit, owner.name, "setMarker", "([Ljava/lang/Object;)V"));
        assertEquals(2, countOpcode(clinit, ANEWARRAY));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void prunesLegacyStringPoolBeforeProtectedRealInitializer() {
        ClassNode owner = new ClassNode();
        owner.version = V1_5;
        owner.access = ACC_PUBLIC;
        owner.name = "test/LegacyPool";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC,
                "digest", "Ljava/security/MessageDigest;", null, null));

        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        LabelNode decrypt = new LabelNode();
        LabelNode realStart = new LabelNode();
        LabelNode tryEnd = new LabelNode();
        LabelNode handler = new LabelNode();
        LabelNode done = new LabelNode();

        clinit.instructions.add(new InsnNode(ICONST_1));
        clinit.instructions.add(new org.objectweb.asm.tree.TypeInsnNode(ANEWARRAY, "java/lang/String"));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new LdcInsnNode("encrypted"));
        clinit.instructions.add(new JumpInsnNode(JSR, decrypt));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new JumpInsnNode(GOTO, realStart));
        clinit.instructions.add(decrypt);
        clinit.instructions.add(new VarInsnNode(ASTORE, 0));
        clinit.instructions.add(new MethodInsnNode(INVOKEVIRTUAL,
                "java/lang/String", "toCharArray", "()[C", false));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new VarInsnNode(RET, 0));

        clinit.instructions.add(realStart);
        clinit.instructions.add(new LdcInsnNode("java.lang.String"));
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC,
                "java/lang/Class", "forName", "(Ljava/lang/String;)Ljava/lang/Class;", false));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new LdcInsnNode("SHA-256"));
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC,
                "java/security/MessageDigest", "getInstance",
                "(Ljava/lang/String;)Ljava/security/MessageDigest;", false));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC,
                owner.name, "digest", "Ljava/security/MessageDigest;"));
        clinit.instructions.add(tryEnd);
        clinit.instructions.add(new JumpInsnNode(GOTO, done));
        clinit.instructions.add(handler);
        clinit.instructions.add(new VarInsnNode(ASTORE, 1));
        clinit.instructions.add(done);
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.tryCatchBlocks.add(new TryCatchBlockNode(realStart, tryEnd, handler, "java/lang/Exception"));
        clinit.maxLocals = 2;
        clinit.maxStack = 2;
        owner.methods.add(clinit);

        TransformContext context = TransformerTestSupport.context(owner);

        assertEquals(1, new ZkmStaticTailPruneTransformer().transform(context));
        assertSame(realStart, clinit.instructions.getFirst());
        assertEquals(1, clinit.tryCatchBlocks.size());
        assertSame(realStart, clinit.tryCatchBlocks.get(0).start);
        assertFalse(hasOpcode(clinit, JSR));
        assertFalse(hasOpcode(clinit, RET));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void prunesPoolBeforeDirectStaticFieldCopy() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/FieldCopyTail";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PUBLIC | ACC_STATIC,
                "mode", "Ltest/Mode;", null, null));

        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        addDeadPoolPrefix(clinit);
        clinit.instructions.add(new FieldInsnNode(GETSTATIC,
                "test/Mode", "NONE", "Ltest/Mode;"));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC,
                owner.name, "mode", "Ltest/Mode;"));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxStack = 2;
        clinit.maxLocals = 0;
        owner.methods.add(clinit);

        TransformContext context = TransformerTestSupport.context(owner);

        assertEquals(1, new ZkmStaticTailPruneTransformer().transform(context));
        assertEquals(GETSTATIC, clinit.instructions.getFirst().getOpcode());
        assertEquals(3, clinit.instructions.size());
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void prunesOnlyThePoolPrefixFromEnumInitializer() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC | ACC_FINAL | ACC_SUPER | ACC_ENUM;
        owner.name = "test/Mode";
        owner.superName = "java/lang/Enum";
        // ZKM can strip ACC_ENUM from enum constant fields while leaving the class itself an enum.
        owner.fields.add(new FieldNode(ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
                "NONE", "Ltest/Mode;", null, null));
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC | ACC_FINAL | ACC_SYNTHETIC,
                "$VALUES", "[Ltest/Mode;", null, null));

        MethodNode constructor = new MethodNode(ACC_PRIVATE, "<init>",
                "(Ljava/lang/String;I)V", null, null);
        constructor.instructions.add(new VarInsnNode(ALOAD, 0));
        constructor.instructions.add(new VarInsnNode(ALOAD, 1));
        constructor.instructions.add(new VarInsnNode(ILOAD, 2));
        constructor.instructions.add(new MethodInsnNode(INVOKESPECIAL,
                "java/lang/Enum", "<init>", "(Ljava/lang/String;I)V", false));
        constructor.instructions.add(new InsnNode(RETURN));
        constructor.maxStack = 3;
        constructor.maxLocals = 3;
        owner.methods.add(constructor);

        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        addDeadPoolPrefix(clinit);
        clinit.instructions.add(new org.objectweb.asm.tree.TypeInsnNode(NEW, owner.name));
        clinit.instructions.add(new InsnNode(DUP));
        clinit.instructions.add(new LdcInsnNode("NONE"));
        clinit.instructions.add(new InsnNode(ICONST_0));
        clinit.instructions.add(new MethodInsnNode(INVOKESPECIAL,
                owner.name, "<init>", "(Ljava/lang/String;I)V", false));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC,
                owner.name, "NONE", "Ltest/Mode;"));
        clinit.instructions.add(new InsnNode(ICONST_1));
        clinit.instructions.add(new org.objectweb.asm.tree.TypeInsnNode(ANEWARRAY, owner.name));
        clinit.instructions.add(new InsnNode(DUP));
        clinit.instructions.add(new InsnNode(ICONST_0));
        clinit.instructions.add(new FieldInsnNode(GETSTATIC,
                owner.name, "NONE", "Ltest/Mode;"));
        clinit.instructions.add(new InsnNode(AASTORE));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC,
                owner.name, "$VALUES", "[Ltest/Mode;"));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxStack = 4;
        clinit.maxLocals = 0;
        owner.methods.add(clinit);

        TransformContext context = TransformerTestSupport.context(owner);

        assertEquals(1, new ZkmStaticTailPruneTransformer().transform(context));
        assertEquals(NEW, clinit.instructions.getFirst().getOpcode());
        assertEquals(2, owner.fields.size());
        assertEquals(2, countOpcode(clinit, PUTSTATIC));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void prunesLegacyPoolBeforeLoopFilledPrimitiveArray() {
        ClassNode owner = new ClassNode();
        owner.version = V1_5;
        owner.access = ACC_PUBLIC;
        owner.name = "test/LoopArrayTail";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC | ACC_FINAL,
                "types", "[B", null, null));

        LabelNode decrypt = new LabelNode();
        LabelNode realStart = new LabelNode();
        LabelNode loop = new LabelNode();
        LabelNode loopEnd = new LabelNode();
        LabelNode handler = new LabelNode();
        LabelNode done = new LabelNode();
        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        clinit.instructions.add(new InsnNode(ICONST_1));
        clinit.instructions.add(new org.objectweb.asm.tree.TypeInsnNode(ANEWARRAY, "java/lang/String"));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new LdcInsnNode("encrypted"));
        clinit.instructions.add(new JumpInsnNode(JSR, decrypt));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new JumpInsnNode(GOTO, realStart));
        clinit.instructions.add(decrypt);
        clinit.instructions.add(new VarInsnNode(ASTORE, 4));
        clinit.instructions.add(new MethodInsnNode(INVOKEVIRTUAL,
                "java/lang/String", "toCharArray", "()[C", false));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new VarInsnNode(RET, 4));

        clinit.instructions.add(realStart);
        clinit.instructions.add(new InsnNode(ICONST_2));
        clinit.instructions.add(new IntInsnNode(NEWARRAY, T_BYTE));
        clinit.instructions.add(new VarInsnNode(ASTORE, 0));
        clinit.instructions.add(new LdcInsnNode("AB"));
        clinit.instructions.add(new VarInsnNode(ASTORE, 1));
        clinit.instructions.add(new InsnNode(ICONST_0));
        clinit.instructions.add(new VarInsnNode(ISTORE, 2));
        clinit.instructions.add(loop);
        clinit.instructions.add(new VarInsnNode(ILOAD, 2));
        clinit.instructions.add(new InsnNode(ICONST_2));
        clinit.instructions.add(new JumpInsnNode(IF_ICMPGE, done));
        clinit.instructions.add(new VarInsnNode(ALOAD, 0));
        clinit.instructions.add(new VarInsnNode(ILOAD, 2));
        clinit.instructions.add(new VarInsnNode(ALOAD, 1));
        clinit.instructions.add(new VarInsnNode(ILOAD, 2));
        clinit.instructions.add(new MethodInsnNode(INVOKEVIRTUAL,
                "java/lang/String", "charAt", "(I)C", false));
        clinit.instructions.add(new InsnNode(I2B));
        clinit.instructions.add(new InsnNode(BASTORE));
        clinit.instructions.add(new org.objectweb.asm.tree.IincInsnNode(2, 1));
        clinit.instructions.add(new JumpInsnNode(GOTO, loop));
        clinit.instructions.add(loopEnd);
        clinit.instructions.add(new JumpInsnNode(GOTO, done));
        clinit.instructions.add(handler);
        clinit.instructions.add(new VarInsnNode(ASTORE, 3));
        clinit.instructions.add(new VarInsnNode(ALOAD, 3));
        clinit.instructions.add(new InsnNode(ATHROW));
        clinit.instructions.add(done);
        clinit.instructions.add(new VarInsnNode(ALOAD, 0));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC, owner.name, "types", "[B"));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.tryCatchBlocks.add(new TryCatchBlockNode(loop, loopEnd, handler, "java/lang/RuntimeException"));
        clinit.maxLocals = 5;
        clinit.maxStack = 4;
        owner.methods.add(clinit);

        TransformContext context = TransformerTestSupport.context(owner);
        assertEquals(1, new ZkmStaticTailPruneTransformer().transform(context));
        assertSame(realStart, clinit.instructions.getFirst());
        assertFalse(hasOpcode(clinit, JSR));
        assertFalse(hasOpcode(clinit, RET));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    private static void addDeadPoolPrefix(MethodNode clinit) {
        clinit.instructions.add(new InsnNode(ICONST_1));
        clinit.instructions.add(new org.objectweb.asm.tree.TypeInsnNode(ANEWARRAY, "java/lang/String"));
        clinit.instructions.add(new InsnNode(POP));
        clinit.instructions.add(new LdcInsnNode("encrypted"));
        clinit.instructions.add(new MethodInsnNode(INVOKEVIRTUAL,
                "java/lang/String", "toCharArray", "()[C", false));
        clinit.instructions.add(new InsnNode(POP));
    }

    private static boolean hasOpcode(MethodNode method, int opcode) {
        for (AbstractInsnNode instruction : method.instructions.toArray()) {
            if (instruction.getOpcode() == opcode) {
                return true;
            }
        }
        return false;
    }

    private static int countOpcode(MethodNode method, int opcode) {
        int count = 0;
        for (AbstractInsnNode instruction : method.instructions.toArray()) {
            if (instruction.getOpcode() == opcode) {
                count++;
            }
        }
        return count;
    }

    private static int countCalls(MethodNode method, String owner, String name, String desc) {
        int count = 0;
        for (AbstractInsnNode instruction : method.instructions.toArray()) {
            if (instruction instanceof MethodInsnNode call
                    && call.owner.equals(owner) && call.name.equals(name) && call.desc.equals(desc)) {
                count++;
            }
        }
        return count;
    }
}
