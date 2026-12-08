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
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.TryCatchBlockNode;
import org.objectweb.asm.tree.VarInsnNode;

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

    @Test
    void recognizesPublicIdentityRethrowButKeepsSynchronizedHandlers() {
        ClassNode owner = owner("test/PublicRethrow");
        String exception = "java/lang/RuntimeException";
        String descriptor = "(L" + exception + ";)L" + exception + ";";
        for (int extraAccess : new int[]{0, ACC_SYNCHRONIZED}) {
            String helperName = extraAccess == 0 ? "plain" : "locked";
            MethodNode identity = new MethodNode(ACC_PUBLIC | ACC_STATIC | extraAccess,
                    helperName, descriptor, null, null);
            identity.instructions.add(new VarInsnNode(ALOAD, 0));
            identity.instructions.add(new InsnNode(ARETURN));
            identity.maxLocals = 1;
            identity.maxStack = 1;
            owner.methods.add(identity);

            MethodNode caller = new MethodNode(ACC_STATIC, "call" + helperName, "()V", null, null);
            LabelNode start = new LabelNode();
            LabelNode end = new LabelNode();
            LabelNode handler = new LabelNode();
            caller.instructions.add(start);
            caller.instructions.add(new MethodInsnNode(INVOKESTATIC, "test/Dependency", "work", "()V", false));
            caller.instructions.add(new InsnNode(RETURN));
            caller.instructions.add(end);
            caller.instructions.add(handler);
            caller.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, helperName, descriptor, false));
            caller.instructions.add(new InsnNode(ATHROW));
            caller.tryCatchBlocks.add(new TryCatchBlockNode(start, end, handler, exception));
            caller.maxStack = 1;
            owner.methods.add(caller);
        }
        TransformContext context = TransformerTestSupport.context(owner);
        new ZkmExceptionTrapCleanupTransformer().transform(context);

        assertEquals(0, owner.methods.get(1).tryCatchBlocks.size());
        assertEquals(1, owner.methods.get(3).tryCatchBlocks.size());
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void preservesIdentityRethrowWhenRemovalWouldExposeALaterHandler() {
        ClassNode owner = owner("test/OrderedHandlers");
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "run", "()V", null, null);
        LabelNode start = new LabelNode();
        LabelNode end = new LabelNode();
        LabelNode identityHandler = new LabelNode();
        LabelNode fallbackHandler = new LabelNode();
        LabelNode done = new LabelNode();
        method.instructions.add(start);
        method.instructions.add(new InsnNode(NOP));
        method.instructions.add(new JumpInsnNode(GOTO, done));
        method.instructions.add(end);
        method.instructions.add(identityHandler);
        method.instructions.add(new InsnNode(ATHROW));
        method.instructions.add(fallbackHandler);
        method.instructions.add(new InsnNode(POP));
        method.instructions.add(new InsnNode(RETURN));
        method.instructions.add(done);
        method.instructions.add(new InsnNode(RETURN));
        method.tryCatchBlocks.add(new TryCatchBlockNode(
                start, end, identityHandler, "java/lang/NumberFormatException"));
        method.tryCatchBlocks.add(new TryCatchBlockNode(
                start, end, fallbackHandler, "java/lang/RuntimeException"));
        method.maxStack = 1;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        new ZkmExceptionTrapCleanupTransformer().transform(context);

        assertEquals(2, method.tryCatchBlocks.size());
        assertEquals("java/lang/NumberFormatException", method.tryCatchBlocks.get(0).type);
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void ignoresDisjointResidualCatchTypes() {
        ClassNode owner = owner("test/DisjointHandlers");
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "run", "()V", null, null);
        LabelNode start = new LabelNode();
        LabelNode end = new LabelNode();
        LabelNode identityHandler = new LabelNode();
        LabelNode ioHandler = new LabelNode();
        LabelNode done = new LabelNode();
        method.instructions.add(start);
        method.instructions.add(new InsnNode(NOP));
        method.instructions.add(new JumpInsnNode(GOTO, done));
        method.instructions.add(end);
        method.instructions.add(identityHandler);
        method.instructions.add(new InsnNode(ATHROW));
        method.instructions.add(ioHandler);
        method.instructions.add(new InsnNode(POP));
        method.instructions.add(new InsnNode(RETURN));
        method.instructions.add(done);
        method.instructions.add(new InsnNode(RETURN));
        method.tryCatchBlocks.add(new TryCatchBlockNode(
                start, end, identityHandler, "java/lang/NumberFormatException"));
        method.tryCatchBlocks.add(new TryCatchBlockNode(
                start, end, ioHandler, "java/io/IOException"));
        method.maxStack = 1;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        assertTrue(new ZkmExceptionTrapCleanupTransformer().transform(context) > 0);

        assertEquals(1, method.tryCatchBlocks.size());
        assertEquals("java/io/IOException", method.tryCatchBlocks.get(0).type);
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void removesIdentityRethrowWhenResidualHandlerCoverageIsEquivalent() {
        ClassNode owner = owner("test/EquivalentHandlers");
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "run", "()V", null, null);
        LabelNode start = new LabelNode();
        LabelNode businessEnd = new LabelNode();
        LabelNode identityHandler = new LabelNode();
        LabelNode residualEnd = new LabelNode();
        LabelNode fallbackHandler = new LabelNode();
        LabelNode done = new LabelNode();
        method.instructions.add(start);
        method.instructions.add(new InsnNode(NOP));
        method.instructions.add(new JumpInsnNode(GOTO, done));
        method.instructions.add(businessEnd);
        method.instructions.add(identityHandler);
        method.instructions.add(new InsnNode(ATHROW));
        method.instructions.add(residualEnd);
        method.instructions.add(fallbackHandler);
        method.instructions.add(new InsnNode(POP));
        method.instructions.add(new InsnNode(RETURN));
        method.instructions.add(done);
        method.instructions.add(new InsnNode(RETURN));
        method.tryCatchBlocks.add(new TryCatchBlockNode(
                start, businessEnd, identityHandler, "java/lang/NumberFormatException"));
        method.tryCatchBlocks.add(new TryCatchBlockNode(
                start, residualEnd, fallbackHandler, "java/lang/RuntimeException"));
        method.maxStack = 1;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        assertTrue(new ZkmExceptionTrapCleanupTransformer().transform(context) > 0);

        assertEquals(1, method.tryCatchBlocks.size());
        assertEquals("java/lang/RuntimeException", method.tryCatchBlocks.get(0).type);
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void removesAcyclicIdentityRethrowChainsAsOneGroup() {
        ClassNode owner = owner("test/IdentityChain");
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "run", "()V", null, null);
        LabelNode start = new LabelNode();
        LabelNode businessEnd = new LabelNode();
        LabelNode firstHandler = new LabelNode();
        LabelNode firstHandlerEnd = new LabelNode();
        LabelNode secondHandler = new LabelNode();
        LabelNode done = new LabelNode();
        method.instructions.add(start);
        method.instructions.add(new InsnNode(NOP));
        method.instructions.add(new JumpInsnNode(GOTO, done));
        method.instructions.add(businessEnd);
        method.instructions.add(firstHandler);
        method.instructions.add(new InsnNode(ATHROW));
        method.instructions.add(firstHandlerEnd);
        method.instructions.add(secondHandler);
        method.instructions.add(new InsnNode(ATHROW));
        method.instructions.add(done);
        method.instructions.add(new InsnNode(RETURN));
        method.tryCatchBlocks.add(new TryCatchBlockNode(
                start, businessEnd, firstHandler, "java/lang/NumberFormatException"));
        method.tryCatchBlocks.add(new TryCatchBlockNode(
                start, firstHandlerEnd, secondHandler, "java/lang/RuntimeException"));
        method.maxStack = 1;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        assertTrue(new ZkmExceptionTrapCleanupTransformer().transform(context) > 0);

        assertTrue(method.tryCatchBlocks.isEmpty());
        assertEquals(0, countOpcode(method, ATHROW));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void preservesCatchAllIdentityRethrow() {
        ClassNode owner = owner("test/CatchAllHandler");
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
        method.tryCatchBlocks.add(new TryCatchBlockNode(start, end, handler, null));
        method.maxStack = 1;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        new ZkmExceptionTrapCleanupTransformer().transform(context);

        assertEquals(1, method.tryCatchBlocks.size());
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    private static ClassNode owner(String name) {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = name;
        owner.superName = "java/lang/Object";
        return owner;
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
