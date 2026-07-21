package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.MethodNode;

import java.util.Optional;

public final class ConstantFolderTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "constant-folder";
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
                    passChanges += foldMethod(method);
                }
            }
            total += passChanges;
        } while (passChanges > 0 && ++passes < 12);
        return total;
    }

    private int foldMethod(MethodNode method) {
        int changes = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            int opcode = insn.getOpcode();
            if (isBinaryInt(opcode)) {
                AbstractInsnNode right = AsmHelper.previousReal(insn);
                AbstractInsnNode left = AsmHelper.previousReal(right);
                Optional<Integer> r = AsmHelper.intValue(right);
                Optional<Integer> l = AsmHelper.intValue(left);
                if (r.isPresent() && l.isPresent()) {
                    int value = intOp(opcode, l.get(), r.get());
                    changes += replace(method, left, insn, value);
                }
            } else if (isBinaryLong(opcode)) {
                AbstractInsnNode right = AsmHelper.previousReal(insn);
                AbstractInsnNode left = AsmHelper.previousReal(right);
                Optional<Long> r = AsmHelper.longValue(right);
                Optional<Long> l = AsmHelper.longValue(left);
                if (r.isPresent() && l.isPresent()) {
                    long value = longOp(opcode, l.get(), r.get());
                    changes += replace(method, left, insn, value);
                }
            } else if (opcode == LSHL || opcode == LSHR || opcode == LUSHR) {
                AbstractInsnNode shift = AsmHelper.previousReal(insn);
                AbstractInsnNode valueInsn = AsmHelper.previousReal(shift);
                Optional<Integer> shiftValue = AsmHelper.intValue(shift);
                Optional<Long> value = AsmHelper.longValue(valueInsn);
                if (shiftValue.isPresent() && value.isPresent()) {
                    long folded = switch (opcode) {
                        case LSHL -> value.get() << shiftValue.get();
                        case LSHR -> value.get() >> shiftValue.get();
                        default -> value.get() >>> shiftValue.get();
                    };
                    changes += replace(method, valueInsn, insn, folded);
                }
            } else if (opcode == I2L || opcode == I2B || opcode == I2C || opcode == I2S) {
                AbstractInsnNode valueInsn = AsmHelper.previousReal(insn);
                Optional<Integer> value = AsmHelper.intValue(valueInsn);
                if (value.isPresent()) {
                    Object folded = switch (opcode) {
                        case I2L -> (long) value.get();
                        case I2B -> (int) (byte) value.get().intValue();
                        case I2C -> (int) (char) value.get().intValue();
                        default -> (int) (short) value.get().intValue();
                    };
                    changes += replace(method, valueInsn, insn, folded);
                }
            } else if (opcode == L2I) {
                AbstractInsnNode valueInsn = AsmHelper.previousReal(insn);
                Optional<Long> value = AsmHelper.longValue(valueInsn);
                if (value.isPresent()) {
                    changes += replace(method, valueInsn, insn, (int) value.get().longValue());
                }
            } else if (opcode == FADD || opcode == FSUB || opcode == FMUL || opcode == FDIV || opcode == FREM) {
                AbstractInsnNode right = AsmHelper.previousReal(insn);
                AbstractInsnNode left = AsmHelper.previousReal(right);
                Optional<Float> r = AsmHelper.floatValue(right);
                Optional<Float> l = AsmHelper.floatValue(left);
                if (r.isPresent() && l.isPresent()) {
                    changes += replace(method, left, insn, floatOp(opcode, l.get(), r.get()));
                }
            } else if (opcode == DADD || opcode == DSUB || opcode == DMUL || opcode == DDIV || opcode == DREM) {
                AbstractInsnNode right = AsmHelper.previousReal(insn);
                AbstractInsnNode left = AsmHelper.previousReal(right);
                Optional<Double> r = AsmHelper.doubleValue(right);
                Optional<Double> l = AsmHelper.doubleValue(left);
                if (r.isPresent() && l.isPresent()) {
                    changes += replace(method, left, insn, doubleOp(opcode, l.get(), r.get()));
                }
            } else if (opcode == LCMP) {
                AbstractInsnNode right = AsmHelper.previousReal(insn);
                AbstractInsnNode left = AsmHelper.previousReal(right);
                Optional<Long> r = AsmHelper.longValue(right);
                Optional<Long> l = AsmHelper.longValue(left);
                if (r.isPresent() && l.isPresent()) {
                    changes += replace(method, left, insn, Long.compare(l.get(), r.get()));
                }
            } else if (opcode == FCMPL || opcode == FCMPG) {
                AbstractInsnNode right = AsmHelper.previousReal(insn);
                AbstractInsnNode left = AsmHelper.previousReal(right);
                Optional<Float> r = AsmHelper.floatValue(right);
                Optional<Float> l = AsmHelper.floatValue(left);
                if (r.isPresent() && l.isPresent()) {
                    changes += replace(method, left, insn, Float.compare(l.get(), r.get()));
                }
            } else if (opcode == DCMPL || opcode == DCMPG) {
                AbstractInsnNode right = AsmHelper.previousReal(insn);
                AbstractInsnNode left = AsmHelper.previousReal(right);
                Optional<Double> r = AsmHelper.doubleValue(right);
                Optional<Double> l = AsmHelper.doubleValue(left);
                if (r.isPresent() && l.isPresent()) {
                    changes += replace(method, left, insn, Double.compare(l.get(), r.get()));
                }
            } else if (opcode == INEG) {
                AbstractInsnNode valueInsn = AsmHelper.previousReal(insn);
                Optional<Integer> value = AsmHelper.intValue(valueInsn);
                if (value.isPresent()) {
                    changes += replace(method, valueInsn, insn, -value.get());
                }
            } else if (opcode == LNEG) {
                AbstractInsnNode valueInsn = AsmHelper.previousReal(insn);
                Optional<Long> value = AsmHelper.longValue(valueInsn);
                if (value.isPresent()) {
                    changes += replace(method, valueInsn, insn, -value.get());
                }
            } else if (opcode == FNEG) {
                AbstractInsnNode valueInsn = AsmHelper.previousReal(insn);
                Optional<Float> value = AsmHelper.floatValue(valueInsn);
                if (value.isPresent()) {
                    changes += replace(method, valueInsn, insn, -value.get());
                }
            } else if (opcode == DNEG) {
                AbstractInsnNode valueInsn = AsmHelper.previousReal(insn);
                Optional<Double> value = AsmHelper.doubleValue(valueInsn);
                if (value.isPresent()) {
                    changes += replace(method, valueInsn, insn, -value.get());
                }
            } else if (opcode == I2F || opcode == I2D) {
                AbstractInsnNode valueInsn = AsmHelper.previousReal(insn);
                Optional<Integer> value = AsmHelper.intValue(valueInsn);
                if (value.isPresent()) {
                    Object folded;
                    if (opcode == I2F) {
                        folded = Float.valueOf(value.get().floatValue());
                    } else {
                        folded = Double.valueOf(value.get().doubleValue());
                    }
                    changes += replace(method, valueInsn, insn, folded);
                }
            } else if (opcode == L2F || opcode == L2D) {
                AbstractInsnNode valueInsn = AsmHelper.previousReal(insn);
                Optional<Long> value = AsmHelper.longValue(valueInsn);
                if (value.isPresent()) {
                    Object folded;
                    if (opcode == L2F) {
                        folded = Float.valueOf(value.get().floatValue());
                    } else {
                        folded = Double.valueOf(value.get().doubleValue());
                    }
                    changes += replace(method, valueInsn, insn, folded);
                }
            } else if (opcode == F2I || opcode == F2L || opcode == F2D) {
                AbstractInsnNode valueInsn = AsmHelper.previousReal(insn);
                Optional<Float> value = AsmHelper.floatValue(valueInsn);
                if (value.isPresent()) {
                    Object folded = switch (opcode) {
                        case F2I -> value.get().intValue();
                        case F2L -> value.get().longValue();
                        default -> value.get().doubleValue();
                    };
                    changes += replace(method, valueInsn, insn, folded);
                }
            } else if (opcode == D2I || opcode == D2L || opcode == D2F) {
                AbstractInsnNode valueInsn = AsmHelper.previousReal(insn);
                Optional<Double> value = AsmHelper.doubleValue(valueInsn);
                if (value.isPresent()) {
                    Object folded = switch (opcode) {
                        case D2I -> value.get().intValue();
                        case D2L -> value.get().longValue();
                        default -> value.get().floatValue();
                    };
                    changes += replace(method, valueInsn, insn, folded);
                }
            }
        }
        return changes;
    }

    private static int replace(MethodNode method, AbstractInsnNode first, AbstractInsnNode last, Object value) {
        for (AbstractInsnNode cursor = first.getNext(); cursor != null && cursor != last; cursor = cursor.getNext()) {
            if (cursor instanceof org.objectweb.asm.tree.LabelNode) {
                return 0;
            }
        }
        InsnList replacement = new InsnList();
        replacement.add(AsmHelper.pushConstant(value));
        method.instructions.insertBefore(first, replacement);
        AsmHelper.removeInclusive(method.instructions, first, last);
        return 1;
    }

    private static boolean isBinaryInt(int opcode) {
        return opcode == IADD || opcode == ISUB || opcode == IMUL || opcode == IDIV || opcode == IREM
                || opcode == IAND || opcode == IOR || opcode == IXOR || opcode == ISHL || opcode == ISHR || opcode == IUSHR;
    }

    private static boolean isBinaryLong(int opcode) {
        return opcode == LADD || opcode == LSUB || opcode == LMUL || opcode == LDIV || opcode == LREM
                || opcode == LAND || opcode == LOR || opcode == LXOR;
    }

    private static int intOp(int opcode, int left, int right) {
        return switch (opcode) {
            case IADD -> left + right;
            case ISUB -> left - right;
            case IMUL -> left * right;
            case IDIV -> left / right;
            case IREM -> left % right;
            case IAND -> left & right;
            case IOR -> left | right;
            case IXOR -> left ^ right;
            case ISHL -> left << right;
            case ISHR -> left >> right;
            case IUSHR -> left >>> right;
            default -> throw new IllegalArgumentException();
        };
    }

    private static long longOp(int opcode, long left, long right) {
        return switch (opcode) {
            case LADD -> left + right;
            case LSUB -> left - right;
            case LMUL -> left * right;
            case LDIV -> left / right;
            case LREM -> left % right;
            case LAND -> left & right;
            case LOR -> left | right;
            case LXOR -> left ^ right;
            default -> throw new IllegalArgumentException();
        };
    }

    private static float floatOp(int opcode, float left, float right) {
        return switch (opcode) {
            case FADD -> left + right;
            case FSUB -> left - right;
            case FMUL -> left * right;
            case FDIV -> left / right;
            case FREM -> left % right;
            default -> throw new IllegalArgumentException();
        };
    }

    private static double doubleOp(int opcode, double left, double right) {
        return switch (opcode) {
            case DADD -> left + right;
            case DSUB -> left - right;
            case DMUL -> left * right;
            case DDIV -> left / right;
            case DREM -> left % right;
            default -> throw new IllegalArgumentException();
        };
    }
}
