package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;

class ZkmFlowTransformerTest implements Opcodes {
    @Test
    void doesNotFoldAConditionalMergeUsingTheLexicallyNearestConstant() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/ConditionalMerge";
        owner.superName = "java/lang/Object";

        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "choose", "(Z)I", null, null);
        LabelNode falseValue = new LabelNode();
        LabelNode merge = new LabelNode();
        method.instructions.add(new InsnNode(ICONST_0));
        method.instructions.add(new VarInsnNode(ISTORE, 2));
        method.instructions.add(new VarInsnNode(ILOAD, 2));
        method.instructions.add(new InsnNode(POP));
        method.instructions.add(new VarInsnNode(ILOAD, 0));
        method.instructions.add(new JumpInsnNode(IFEQ, falseValue));
        method.instructions.add(new InsnNode(ICONST_1));
        method.instructions.add(new JumpInsnNode(GOTO, merge));
        method.instructions.add(falseValue);
        method.instructions.add(new InsnNode(ICONST_0));
        method.instructions.add(merge);
        method.instructions.add(new VarInsnNode(ISTORE, 1));
        method.instructions.add(new VarInsnNode(ILOAD, 1));
        method.instructions.add(new InsnNode(IRETURN));
        method.maxLocals = 3;
        method.maxStack = 1;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        assertTrue(new ZkmFlowTransformer().transform(context) > 0);
        assertTrue(hasLoad(method, 1));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void doesNotTreatAConditionallyOverwrittenReferenceParameterAsStable() {
        ClassNode owner = owner("test/ReferenceParameter");
        MethodNode method = new MethodNode(
                ACC_PUBLIC | ACC_STATIC, "isNull", "(Ljava/lang/Object;Z)Z", null, null);
        LabelNode merge = new LabelNode();
        LabelNode nonNull = new LabelNode();
        method.instructions.add(new VarInsnNode(ILOAD, 1));
        method.instructions.add(new JumpInsnNode(IFEQ, merge));
        method.instructions.add(new InsnNode(ACONST_NULL));
        method.instructions.add(new VarInsnNode(ASTORE, 0));
        method.instructions.add(merge);
        method.instructions.add(new VarInsnNode(ALOAD, 0));
        method.instructions.add(new JumpInsnNode(IFNONNULL, nonNull));
        method.instructions.add(new InsnNode(ICONST_1));
        method.instructions.add(new InsnNode(IRETURN));
        method.instructions.add(nonNull);
        method.instructions.add(new InsnNode(ICONST_0));
        method.instructions.add(new InsnNode(IRETURN));
        method.maxLocals = 2;
        method.maxStack = 1;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        assertEquals(0, new ZkmFlowTransformer().transform(context));
        assertTrue(hasLoad(method, ALOAD, 0));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void doesNotTreatAConditionallyOverwrittenLongParameterAsStable() {
        ClassNode owner = owner("test/LongParameter");
        MethodNode method = new MethodNode(
                ACC_PUBLIC | ACC_STATIC, "isZero", "(JZ)Z", null, null);
        LabelNode merge = new LabelNode();
        LabelNode nonZero = new LabelNode();
        method.instructions.add(new VarInsnNode(ILOAD, 2));
        method.instructions.add(new JumpInsnNode(IFEQ, merge));
        method.instructions.add(new InsnNode(LCONST_0));
        method.instructions.add(new VarInsnNode(LSTORE, 0));
        method.instructions.add(merge);
        method.instructions.add(new VarInsnNode(LLOAD, 0));
        method.instructions.add(new InsnNode(LCONST_0));
        method.instructions.add(new InsnNode(LCMP));
        method.instructions.add(new JumpInsnNode(IFNE, nonZero));
        method.instructions.add(new InsnNode(ICONST_1));
        method.instructions.add(new InsnNode(IRETURN));
        method.instructions.add(nonZero);
        method.instructions.add(new InsnNode(ICONST_0));
        method.instructions.add(new InsnNode(IRETURN));
        method.maxLocals = 3;
        method.maxStack = 4;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        assertEquals(0, new ZkmFlowTransformer().transform(context));
        assertTrue(hasLoad(method, LLOAD, 0));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void foldsAConstantArithmeticComparisonAtTheBranchSite() {
        ClassNode owner = owner("test/ArithmeticBranch");
        MethodNode method = new MethodNode(
                ACC_PUBLIC | ACC_STATIC, "value", "()I", null, null);
        LabelNode wrong = new LabelNode();
        method.instructions.add(new InsnNode(ICONST_4));
        method.instructions.add(new InsnNode(ICONST_1));
        method.instructions.add(new InsnNode(IXOR));
        method.instructions.add(new InsnNode(ICONST_5));
        method.instructions.add(new JumpInsnNode(IF_ICMPNE, wrong));
        method.instructions.add(new InsnNode(ICONST_1));
        method.instructions.add(new InsnNode(IRETURN));
        method.instructions.add(wrong);
        method.instructions.add(new InsnNode(ICONST_0));
        method.instructions.add(new InsnNode(IRETURN));
        method.maxLocals = 0;
        method.maxStack = 2;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        assertEquals(1, new ZkmFlowTransformer().transform(context));
        assertFalse(hasConditionalJump(method));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void foldsAConstantTableSwitchKey() {
        ClassNode owner = owner("test/ConstantSwitch");
        MethodNode method = new MethodNode(
                ACC_PUBLIC | ACC_STATIC, "value", "()I", null, null);
        LabelNode fallback = new LabelNode();
        LabelNode zero = new LabelNode();
        LabelNode one = new LabelNode();
        method.instructions.add(new InsnNode(ICONST_1));
        method.instructions.add(new TableSwitchInsnNode(
                0, 1, fallback, zero, one));
        method.instructions.add(zero);
        method.instructions.add(new InsnNode(ICONST_0));
        method.instructions.add(new InsnNode(IRETURN));
        method.instructions.add(one);
        method.instructions.add(new InsnNode(ICONST_1));
        method.instructions.add(new InsnNode(IRETURN));
        method.instructions.add(fallback);
        method.instructions.add(new InsnNode(ICONST_M1));
        method.instructions.add(new InsnNode(IRETURN));
        method.maxLocals = 0;
        method.maxStack = 1;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        assertEquals(1, new ZkmFlowTransformer().transform(context));
        assertFalse(hasSwitch(method));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    private static boolean hasLoad(MethodNode method, int local) {
        return hasLoad(method, ILOAD, local);
    }

    private static boolean hasLoad(MethodNode method, int opcode, int local) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof VarInsnNode load
                    && load.getOpcode() == opcode
                    && load.var == local) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasConditionalJump(MethodNode method) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof JumpInsnNode jump && jump.getOpcode() != GOTO) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasSwitch(MethodNode method) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof TableSwitchInsnNode) {
                return true;
            }
        }
        return false;
    }

    private static ClassNode owner(String name) {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = name;
        owner.superName = "java/lang/Object";
        return owner;
    }
}
