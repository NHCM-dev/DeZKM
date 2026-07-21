package dev.nhcm.util;

import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FrameNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.IntInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.LineNumberNode;
import org.objectweb.asm.tree.MethodNode;

import java.util.ArrayList;
import java.util.List;
import java.util.Optional;

public final class AsmHelper implements Opcodes {
    private AsmHelper() {
    }

    public static AbstractInsnNode nextReal(AbstractInsnNode insn) {
        AbstractInsnNode next = insn == null ? null : insn.getNext();
        while (next instanceof LabelNode || next instanceof LineNumberNode || next instanceof FrameNode) {
            next = next.getNext();
        }
        return next;
    }

    public static AbstractInsnNode previousReal(AbstractInsnNode insn) {
        AbstractInsnNode prev = insn == null ? null : insn.getPrevious();
        while (prev instanceof LabelNode || prev instanceof LineNumberNode || prev instanceof FrameNode) {
            prev = prev.getPrevious();
        }
        return prev;
    }

    public static List<AbstractInsnNode> realInstructions(MethodNode method) {
        List<AbstractInsnNode> result = new ArrayList<>();
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof LabelNode) && !(insn instanceof LineNumberNode) && !(insn instanceof FrameNode)) {
                result.add(insn);
            }
        }
        return result;
    }

    public static Optional<Integer> intValue(AbstractInsnNode insn) {
        if (insn == null) {
            return Optional.empty();
        }
        int opcode = insn.getOpcode();
        if (opcode >= ICONST_M1 && opcode <= ICONST_5) {
            return Optional.of(opcode - ICONST_0);
        }
        if (opcode == BIPUSH || opcode == SIPUSH) {
            return Optional.of(((IntInsnNode) insn).operand);
        }
        if (insn instanceof LdcInsnNode ldc && ldc.cst instanceof Integer value) {
            return Optional.of(value);
        }
        return Optional.empty();
    }

    public static Optional<Long> longValue(AbstractInsnNode insn) {
        if (insn == null) {
            return Optional.empty();
        }
        int opcode = insn.getOpcode();
        if (opcode == LCONST_0) {
            return Optional.of(0L);
        }
        if (opcode == LCONST_1) {
            return Optional.of(1L);
        }
        if (insn instanceof LdcInsnNode ldc && ldc.cst instanceof Long value) {
            return Optional.of(value);
        }
        return Optional.empty();
    }

    public static Optional<Float> floatValue(AbstractInsnNode insn) {
        if (insn == null) {
            return Optional.empty();
        }
        int opcode = insn.getOpcode();
        if (opcode == FCONST_0) {
            return Optional.of(0.0f);
        }
        if (opcode == FCONST_1) {
            return Optional.of(1.0f);
        }
        if (opcode == FCONST_2) {
            return Optional.of(2.0f);
        }
        if (insn instanceof LdcInsnNode ldc && ldc.cst instanceof Float value) {
            return Optional.of(value);
        }
        return Optional.empty();
    }

    public static Optional<Double> doubleValue(AbstractInsnNode insn) {
        if (insn == null) {
            return Optional.empty();
        }
        int opcode = insn.getOpcode();
        if (opcode == DCONST_0) {
            return Optional.of(0.0d);
        }
        if (opcode == DCONST_1) {
            return Optional.of(1.0d);
        }
        if (insn instanceof LdcInsnNode ldc && ldc.cst instanceof Double value) {
            return Optional.of(value);
        }
        return Optional.empty();
    }

    public static Optional<Object> constantValue(AbstractInsnNode insn) {
        if (insn == null) {
            return Optional.empty();
        }
        Optional<Integer> intValue = intValue(insn);
        if (intValue.isPresent()) {
            return Optional.of(intValue.get());
        }
        Optional<Long> longValue = longValue(insn);
        if (longValue.isPresent()) {
            return Optional.of(longValue.get());
        }
        int opcode = insn.getOpcode();
        if (opcode == FCONST_0) {
            return Optional.of(0.0f);
        }
        if (opcode == FCONST_1) {
            return Optional.of(1.0f);
        }
        if (opcode == FCONST_2) {
            return Optional.of(2.0f);
        }
        if (opcode == DCONST_0) {
            return Optional.of(0.0d);
        }
        if (opcode == DCONST_1) {
            return Optional.of(1.0d);
        }
        if (insn instanceof LdcInsnNode ldc) {
            if (ldc.cst instanceof String || ldc.cst instanceof Float || ldc.cst instanceof Double || ldc.cst instanceof Type) {
                return Optional.of(ldc.cst);
            }
        }
        return Optional.empty();
    }

    public static int constantSlotSize(AbstractInsnNode insn) {
        if (longValue(insn).isPresent() || doubleValue(insn).isPresent()) {
            return 2;
        }
        if (constantValue(insn).isPresent()) {
            return 1;
        }
        return 0;
    }

    public static AbstractInsnNode pushConstant(Object value) {
        if (value instanceof Boolean bool) {
            return pushInt(bool ? 1 : 0);
        }
        if (value instanceof Byte || value instanceof Short || value instanceof Character || value instanceof Integer) {
            int intValue = value instanceof Character c ? c : ((Number) value).intValue();
            return pushInt(intValue);
        }
        if (value instanceof Long longValue) {
            if (longValue == 0L) {
                return new InsnNode(LCONST_0);
            }
            if (longValue == 1L) {
                return new InsnNode(LCONST_1);
            }
            return new LdcInsnNode(longValue);
        }
        if (value instanceof Float floatValue) {
            if (floatValue == 0.0f) {
                return new InsnNode(FCONST_0);
            }
            if (floatValue == 1.0f) {
                return new InsnNode(FCONST_1);
            }
            if (floatValue == 2.0f) {
                return new InsnNode(FCONST_2);
            }
            return new LdcInsnNode(floatValue);
        }
        if (value instanceof Double doubleValue) {
            if (doubleValue == 0.0d) {
                return new InsnNode(DCONST_0);
            }
            if (doubleValue == 1.0d) {
                return new InsnNode(DCONST_1);
            }
            return new LdcInsnNode(doubleValue);
        }
        if (value instanceof String stringValue) {
            return new LdcInsnNode(stringValue);
        }
        throw new IllegalArgumentException("Unsupported constant: " + value);
    }

    public static AbstractInsnNode pushInt(int value) {
        if (value >= -1 && value <= 5) {
            return new InsnNode(ICONST_0 + value);
        }
        if (value >= Byte.MIN_VALUE && value <= Byte.MAX_VALUE) {
            return new IntInsnNode(BIPUSH, value);
        }
        if (value >= Short.MIN_VALUE && value <= Short.MAX_VALUE) {
            return new IntInsnNode(SIPUSH, value);
        }
        return new LdcInsnNode(value);
    }

    public static void removeInclusive(InsnList instructions, AbstractInsnNode first, AbstractInsnNode last) {
        AbstractInsnNode cursor = first;
        while (cursor != null) {
            AbstractInsnNode next = cursor.getNext();
            // Labels may be referenced by jumps, switches, line numbers, or exception
            // table entries outside this range. Keep metadata anchors in place and let
            // the later unreachable-code pass scrub labels that are genuinely dead.
            if (cursor.getOpcode() >= 0) {
                instructions.remove(cursor);
            }
            if (cursor == last) {
                break;
            }
            cursor = next;
        }
    }

    public static boolean isStaticFieldOf(FieldInsnNode field, String desc) {
        return field.getOpcode() == GETSTATIC && field.desc.equals(desc);
    }

    public static int returnOpcodeFor(Type type) {
        return switch (type.getSort()) {
            case Type.VOID -> RETURN;
            case Type.LONG -> LRETURN;
            case Type.FLOAT -> FRETURN;
            case Type.DOUBLE -> DRETURN;
            case Type.ARRAY, Type.OBJECT -> ARETURN;
            default -> IRETURN;
        };
    }

    public static boolean isConditionalJump(AbstractInsnNode insn) {
        if (!(insn instanceof JumpInsnNode)) {
            return false;
        }
        int opcode = insn.getOpcode();
        return opcode >= IFEQ && opcode <= IF_ACMPNE || opcode == IFNULL || opcode == IFNONNULL;
    }
}
