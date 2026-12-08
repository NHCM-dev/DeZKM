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
import org.objectweb.asm.tree.LocalVariableNode;
import org.objectweb.asm.tree.LookupSwitchInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;
import org.objectweb.asm.tree.TryCatchBlockNode;
import org.objectweb.asm.tree.VarInsnNode;
import org.objectweb.asm.tree.IincInsnNode;

import java.util.HashSet;
import java.util.Optional;
import java.util.Set;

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
                    passChanges += clean(context, method);
                }
            }
            total += passChanges;
        } while (passChanges > 0 && ++passes < 8);
        return total;
    }

    private int clean(TransformContext context, MethodNode method) {
        int changes = removeUnusedMetadata(method);
        Set<Integer> usedLocals = usedLocals(method);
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

            if (insn instanceof VarInsnNode store
                    && isLocalStore(store.getOpcode())
                    && !usedLocals.contains(store.var)) {
                AbstractInsnNode value = AsmHelper.previousReal(store);
                int slots = pureConstantSlots(value);
                int expectedSlots = store.getOpcode() == LSTORE || store.getOpcode() == DSTORE ? 2 : 1;
                if (value != null && value.getNext() == store && slots == expectedSlots) {
                    method.instructions.remove(store);
                    method.instructions.remove(value);
                    changes++;
                    continue;
                }
                method.instructions.set(store, new InsnNode(expectedSlots == 2 ? POP2 : POP));
                changes++;
                continue;
            }

            if (opcode == POP || opcode == POP2) {
                if (removeSimplePureDiscard(method, insn)) {
                    changes++;
                    continue;
                }
                AbstractInsnNode value = AsmHelper.previousReal(insn);
                int slots = pureConstantSlots(value);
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

    private static boolean removeSimplePureDiscard(MethodNode method, AbstractInsnNode pop) {
        int outputSlots = pop.getOpcode() == POP ? 1 : 2;
        AbstractInsnNode end = AsmHelper.previousReal(pop);
        if (end == null || end.getNext() != pop) {
            return false;
        }

        AbstractInsnNode start = pureExpressionStart(end, outputSlots, 0);
        if (start != null) {
            AsmHelper.removeInclusive(method.instructions, start, pop);
            return true;
        }
        return false;
    }

    private static AbstractInsnNode pureExpressionStart(AbstractInsnNode end, int slots, int depth) {
        if (end == null || depth >= 12) {
            return null;
        }
        int opcode = end.getOpcode();
        if (pureConstantSlots(end) == slots || isLoadWithSlots(end, slots)
                || (slots == 1 && (opcode == ACONST_NULL || opcode == DUP))
                || (slots == 2 && opcode == DUP2)) {
            return end;
        }
        ConversionShape conversion = conversionShape(opcode);
        if (conversion != null && conversion.outputSlots == slots) {
            return pureExpressionStart(end.getPrevious(), conversion.inputSlots, depth + 1);
        }
        BinaryShape binary = binaryShape(opcode);
        if (binary != null && binary.outputSlots == slots) {
            AbstractInsnNode right = pureExpressionStart(end.getPrevious(), binary.rightSlots, depth + 1);
            if (right != null) {
                return pureExpressionStart(right.getPrevious(), binary.leftSlots, depth + 1);
            }
        }
        return null;
    }

    private static int pureConstantSlots(AbstractInsnNode instruction) {
        if (instruction instanceof org.objectweb.asm.tree.LdcInsnNode ldc
                && !(ldc.cst instanceof Number || ldc.cst instanceof String)) {
            return 0;
        }
        return AsmHelper.constantSlotSize(instruction);
    }

    private static ConversionShape conversionShape(int opcode) {
        return switch (opcode) {
            case I2L, F2L -> new ConversionShape(1, 2);
            case D2L -> new ConversionShape(2, 2);
            case I2D, F2D -> new ConversionShape(1, 2);
            case L2D -> new ConversionShape(2, 2);
            case L2I, L2F -> new ConversionShape(2, 1);
            case D2I, D2F -> new ConversionShape(2, 1);
            case I2F, F2I, I2B, I2C, I2S -> new ConversionShape(1, 1);
            case INEG, FNEG -> new ConversionShape(1, 1);
            case LNEG, DNEG -> new ConversionShape(2, 2);
            default -> null;
        };
    }

    private static BinaryShape binaryShape(int opcode) {
        return switch (opcode) {
            case IADD, ISUB, IMUL, IAND, IOR, IXOR, ISHL, ISHR, IUSHR,
                    FADD, FSUB, FMUL, FDIV, FREM -> new BinaryShape(1, 1, 1);
            case LSHL, LSHR, LUSHR -> new BinaryShape(2, 1, 2);
            case LADD, LSUB, LMUL, LAND, LOR, LXOR,
                    DADD, DSUB, DMUL, DDIV, DREM -> new BinaryShape(2, 2, 2);
            default -> null;
        };
    }

    private record ConversionShape(int inputSlots, int outputSlots) {
    }

    private record BinaryShape(int leftSlots, int rightSlots, int outputSlots) {
    }

    private static Set<Integer> usedLocals(MethodNode method) {
        Set<Integer> result = new HashSet<>();
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof VarInsnNode variable && (isPrimitiveLoad(variable.getOpcode())
                    || variable.getOpcode() == ALOAD || variable.getOpcode() == RET)) {
                result.add(variable.var);
            } else if (insn instanceof IincInsnNode iinc) {
                result.add(iinc.var);
            }
        }
        return result;
    }

    private static int removeUnusedMetadata(MethodNode method) {
        Set<LabelNode> referenced = new HashSet<>();
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof JumpInsnNode jump) {
                referenced.add(jump.label);
            } else if (insn instanceof TableSwitchInsnNode table) {
                referenced.add(table.dflt);
                referenced.addAll(table.labels);
            } else if (insn instanceof LookupSwitchInsnNode lookup) {
                referenced.add(lookup.dflt);
                referenced.addAll(lookup.labels);
            } else if (insn instanceof LineNumberNode line) {
                referenced.add(line.start);
            }
        }
        if (method.tryCatchBlocks != null) {
            for (TryCatchBlockNode block : method.tryCatchBlocks) {
                referenced.add(block.start);
                referenced.add(block.end);
                referenced.add(block.handler);
            }
        }
        if (method.localVariables != null) {
            for (LocalVariableNode local : method.localVariables) {
                referenced.add(local.start);
                referenced.add(local.end);
            }
        }

        int removed = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof FrameNode
                    || insn instanceof LabelNode label && !referenced.contains(label)) {
                method.instructions.remove(insn);
                removed++;
            }
        }
        return removed;
    }

    private static boolean isPrimitiveLoad(int opcode) {
        return opcode == ILOAD || opcode == LLOAD || opcode == FLOAD || opcode == DLOAD;
    }

    private static boolean isLocalStore(int opcode) {
        return opcode == ISTORE || opcode == LSTORE || opcode == FSTORE || opcode == DSTORE || opcode == ASTORE;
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
        for (AbstractInsnNode next = insn.getNext(); next != null && next.getOpcode() < 0; next = next.getNext()) {
            if (next == target) {
                return true;
            }
        }
        return false;
    }
}
