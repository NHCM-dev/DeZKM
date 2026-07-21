package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FrameNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LineNumberNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.Optional;

public final class PeepholeCleanupTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "peephole-cleanup";
    }

    @Override
    public int transform(TransformContext context) {
        int total = 0;
        int passChanges;
        int passes = 0;
        do {
            passChanges = 0;
            for (JarClass jarClass : context.classes()) {
                if (context.isClassExcluded(jarClass)) {
                    continue;
                }
                for (MethodNode method : jarClass.node().methods) {
                    if (context.isMethodExcluded(jarClass.node(), method)) {
                        continue;
                    }
                    passChanges += clean(method);
                }
            }
            total += passChanges;
        } while (passChanges > 0 && ++passes < 8);
        return total;
    }

    private int clean(MethodNode method) {
        int changes = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            int opcode = insn.getOpcode();
            if (opcode == NOP) {
                method.instructions.remove(insn);
                changes++;
                continue;
            }

            if (insn instanceof JumpInsnNode jump && opcode == GOTO && isNextLabel(insn, jump.label)) {
                method.instructions.remove(insn);
                changes++;
                continue;
            }

            if (insn instanceof JumpInsnNode jump) {
                if (foldSingleIntCondition(method, jump) || foldIntComparison(method, jump)) {
                    changes++;
                    continue;
                }
            }

            if (opcode == POP || opcode == POP2) {
                AbstractInsnNode value = AsmHelper.previousReal(insn);
                int slots = AsmHelper.constantSlotSize(value);
                if (value != null && value.getNext() == insn
                        && (slots == (opcode == POP ? 1 : 2)
                        || isLoadWithSlots(value, opcode == POP ? 1 : 2))) {
                    method.instructions.remove(insn);
                    method.instructions.remove(value);
                    changes++;
                }
                continue;
            }

            if ((opcode == DUP || opcode == DUP2) && AsmHelper.nextReal(insn) instanceof InsnNode next) {
                if (insn.getNext() == next
                        && ((opcode == DUP && next.getOpcode() == POP)
                        || (opcode == DUP2 && next.getOpcode() == POP2))) {
                    method.instructions.remove(next);
                    method.instructions.remove(insn);
                    changes++;
                    continue;
                }
            }

            if (opcode == SWAP && insn.getNext() instanceof InsnNode next && next.getOpcode() == SWAP) {
                method.instructions.remove(next);
                method.instructions.remove(insn);
                changes++;
            }
        }
        return changes;
    }

    private static boolean foldSingleIntCondition(MethodNode method, JumpInsnNode jump) {
        int opcode = jump.getOpcode();
        if (opcode < IFEQ || opcode > IFLE) {
            return false;
        }
        AbstractInsnNode valueInsn = AsmHelper.previousReal(jump);
        Optional<Integer> value = AsmHelper.intValue(valueInsn);
        if (value.isEmpty() || valueInsn.getNext() != jump) {
            return false;
        }
        replaceKnownBranch(method, valueInsn, jump, singleIntJump(opcode, value.get()));
        return true;
    }

    private static boolean foldIntComparison(MethodNode method, JumpInsnNode jump) {
        int opcode = jump.getOpcode();
        if (opcode < IF_ICMPEQ || opcode > IF_ICMPLE) {
            return false;
        }
        AbstractInsnNode rightInsn = AsmHelper.previousReal(jump);
        AbstractInsnNode leftInsn = AsmHelper.previousReal(rightInsn);
        Optional<Integer> right = AsmHelper.intValue(rightInsn);
        Optional<Integer> left = AsmHelper.intValue(leftInsn);
        if (left.isEmpty() || right.isEmpty()
                || leftInsn.getNext() != rightInsn
                || rightInsn.getNext() != jump) {
            return false;
        }
        replaceKnownBranch(method, leftInsn, jump, intJump(opcode, left.get(), right.get()));
        return true;
    }

    private static void replaceKnownBranch(MethodNode method, AbstractInsnNode first, JumpInsnNode jump, boolean takeBranch) {
        if (takeBranch) {
            method.instructions.insertBefore(first, new JumpInsnNode(GOTO, jump.label));
        }
        AsmHelper.removeInclusive(method.instructions, first, jump);
    }

    private static boolean singleIntJump(int opcode, int value) {
        return switch (opcode) {
            case IFEQ -> value == 0;
            case IFNE -> value != 0;
            case IFLT -> value < 0;
            case IFGE -> value >= 0;
            case IFGT -> value > 0;
            case IFLE -> value <= 0;
            default -> false;
        };
    }

    private static boolean intJump(int opcode, int left, int right) {
        return switch (opcode) {
            case IF_ICMPEQ -> left == right;
            case IF_ICMPNE -> left != right;
            case IF_ICMPLT -> left < right;
            case IF_ICMPGE -> left >= right;
            case IF_ICMPGT -> left > right;
            case IF_ICMPLE -> left <= right;
            default -> false;
        };
    }

    private static boolean isLoadWithSlots(AbstractInsnNode insn, int slots) {
        if (!(insn instanceof VarInsnNode load)) {
            return false;
        }
        int opcode = load.getOpcode();
        if (slots == 1) {
            return opcode == ILOAD || opcode == FLOAD || opcode == ALOAD;
        }
        return opcode == LLOAD || opcode == DLOAD;
    }

    private static boolean isNextLabel(AbstractInsnNode insn, LabelNode target) {
        AbstractInsnNode next = insn.getNext();
        while (next instanceof LineNumberNode || next instanceof FrameNode) {
            next = next.getNext();
        }
        return next == target;
    }
}
