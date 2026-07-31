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
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ZkmNumberTransformerTest implements Opcodes {
    @Test
    void resolvesLegacyFixedKeyLongPoolVariant() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/FixedKeyNumbers";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC, "pool", "[J", null, null));

        MethodNode decrypt = new MethodNode(ACC_PRIVATE | ACC_STATIC, "decrypt", "(IJ)I", null, null);
        decrypt.instructions.add(new VarInsnNode(ILOAD, 0));
        decrypt.instructions.add(new InsnNode(ICONST_3));
        decrypt.instructions.add(new InsnNode(IXOR));
        decrypt.instructions.add(new InsnNode(ICONST_5));
        decrypt.instructions.add(new InsnNode(IXOR));
        decrypt.instructions.add(new VarInsnNode(ISTORE, 3));
        decrypt.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "pool", "[J"));
        decrypt.instructions.add(new VarInsnNode(ILOAD, 3));
        decrypt.instructions.add(new InsnNode(LALOAD));
        decrypt.instructions.add(new LdcInsnNode(9L));
        decrypt.instructions.add(new InsnNode(LXOR));
        decrypt.instructions.add(new InsnNode(L2I));
        decrypt.instructions.add(new InsnNode(IRETURN));
        decrypt.maxLocals = 4;
        decrypt.maxStack = 4;
        owner.methods.add(decrypt);

        MethodNode caller = new MethodNode(ACC_PUBLIC | ACC_STATIC, "value", "()I", null, null);
        caller.instructions.add(new InsnNode(ICONST_4));
        caller.instructions.add(new LdcInsnNode(123L));
        caller.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, "decrypt", "(IJ)I", false));
        caller.instructions.add(new InsnNode(IRETURN));
        caller.maxStack = 3;
        owner.methods.add(caller);

        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(owner.name, "pool", "[J", new long[]{0L, 0L, 77L ^ 9L});

        assertEquals(1, new ZkmNumberTransformer().transform(context));
        assertFalse(hasCall(caller, owner.name, "decrypt", "(IJ)I"));
        assertEquals(77, lastIntConstant(caller));
        assertTrue(hasOpcode(caller, POP));
        assertTrue(hasOpcode(caller, POP2));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void resolvesConstantsKeptBelowBalancedUnrelatedInstructions() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/SeparatedNumbers";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC, "pool", "[J", null, null));

        MethodNode decrypt = new MethodNode(ACC_PRIVATE | ACC_STATIC, "decrypt", "(IJ)I", null, null);
        decrypt.instructions.add(new VarInsnNode(ILOAD, 0));
        decrypt.instructions.add(new VarInsnNode(LLOAD, 1));
        decrypt.instructions.add(new LdcInsnNode(32767L));
        decrypt.instructions.add(new InsnNode(LAND));
        decrypt.instructions.add(new InsnNode(L2I));
        decrypt.instructions.add(new InsnNode(IXOR));
        decrypt.instructions.add(new IntInsnNode(BIPUSH, 5));
        decrypt.instructions.add(new InsnNode(IXOR));
        decrypt.instructions.add(new VarInsnNode(ISTORE, 3));
        decrypt.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "pool", "[J"));
        decrypt.instructions.add(new VarInsnNode(ILOAD, 3));
        decrypt.instructions.add(new InsnNode(LALOAD));
        decrypt.instructions.add(new VarInsnNode(LLOAD, 1));
        decrypt.instructions.add(new InsnNode(LXOR));
        decrypt.instructions.add(new InsnNode(L2I));
        decrypt.instructions.add(new InsnNode(IRETURN));
        decrypt.maxLocals = 4;
        decrypt.maxStack = 4;
        owner.methods.add(decrypt);

        MethodNode caller = new MethodNode(ACC_PUBLIC | ACC_STATIC, "value", "()I", null, null);
        caller.instructions.add(new IntInsnNode(BIPUSH, 7));
        caller.instructions.add(new InsnNode(ICONST_1));
        caller.instructions.add(new VarInsnNode(ISTORE, 0));
        caller.instructions.add(new LdcInsnNode(0L));
        caller.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, "decrypt", "(IJ)I", false));
        caller.instructions.add(new InsnNode(IRETURN));
        caller.maxLocals = 1;
        caller.maxStack = 3;
        owner.methods.add(caller);

        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(owner.name, "pool", "[J", new long[]{0L, 0L, 123L});

        assertEquals(1, new ZkmNumberTransformer().transform(context));
        assertFalse(hasCall(caller, owner.name, "decrypt", "(IJ)I"));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
        assertEquals(123, lastIntConstant(caller));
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

    private static boolean hasOpcode(MethodNode method, int opcode) {
        for (AbstractInsnNode instruction : method.instructions.toArray()) {
            if (instruction.getOpcode() == opcode) {
                return true;
            }
        }
        return false;
    }

    private static int lastIntConstant(MethodNode method) {
        int result = Integer.MIN_VALUE;
        for (AbstractInsnNode instruction : method.instructions.toArray()) {
            java.util.Optional<Integer> value = dev.nhcm.util.AsmHelper.intValue(instruction);
            if (value.isPresent()) {
                result = value.get();
            }
        }
        return result;
    }
}
