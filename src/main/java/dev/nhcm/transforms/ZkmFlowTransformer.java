package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

public final class ZkmFlowTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-flow";
    }

    @Override
    public int transform(TransformContext context) {
        if (!context.options().cleanFlow) {
            return 0;
        }

        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                changes += removeLongCompareNoise(method);
                changes += removeSingleVarFakeJumps(method, ILOAD, IFEQ, IFNE);
                changes += removeSingleVarFakeJumps(method, ALOAD, IFNULL, IFNONNULL);
                changes += removeLongCompareNoise(method);
            }
        }
        return changes;
    }

    private int removeLongCompareNoise(MethodNode method) {
        int changes = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn.getOpcode() != LLOAD) {
                continue;
            }
            AbstractInsnNode n1 = AsmHelper.nextReal(insn);
            AbstractInsnNode n2 = AsmHelper.nextReal(n1);
            AbstractInsnNode n3 = AsmHelper.nextReal(n2);
            if (n1 != null && n1.getOpcode() == LCONST_0
                    && n2 != null && n2.getOpcode() == LCMP
                    && n3 instanceof JumpInsnNode jump
                    && (jump.getOpcode() == IFLT || jump.getOpcode() == IFLE || jump.getOpcode() == IFGE || jump.getOpcode() == IFGT)) {
                AsmHelper.removeInclusive(method.instructions, insn, n3);
                changes++;
            }
        }
        return changes;
    }

    private int removeSingleVarFakeJumps(MethodNode method, int loadOpcode, int opA, int opB) {
        int fakeVar = -1;
        int neverPassOpcode = -1;
        int changes = 0;

        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof VarInsnNode load) || load.getOpcode() != loadOpcode) {
                continue;
            }
            AbstractInsnNode next = AsmHelper.nextReal(load);
            if (next instanceof JumpInsnNode jump && (jump.getOpcode() == opA || jump.getOpcode() == opB)) {
                fakeVar = load.var;
                neverPassOpcode = jump.getOpcode();
                AsmHelper.removeInclusive(method.instructions, load, jump);
                changes++;
                break;
            }
        }

        if (fakeVar < 0) {
            return changes;
        }

        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof VarInsnNode load) || load.getOpcode() != loadOpcode || load.var != fakeVar) {
                continue;
            }
            AbstractInsnNode next = AsmHelper.nextReal(load);
            if (!(next instanceof JumpInsnNode jump) || !(jump.getOpcode() == opA || jump.getOpcode() == opB)) {
                continue;
            }
            if (jump.getOpcode() != neverPassOpcode) {
                method.instructions.insertBefore(load, new JumpInsnNode(GOTO, jump.label));
            }
            AsmHelper.removeInclusive(method.instructions, load, jump);
            changes++;
        }

        return changes;
    }
}
