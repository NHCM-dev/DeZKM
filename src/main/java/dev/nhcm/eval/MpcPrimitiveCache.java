package dev.nhcm.eval;

import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.MethodNode;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;

/** Shares results for read-only numeric loops whose complete inputs are available. */
final class MpcPrimitiveCache implements Opcodes {
    private static final int MAX_RESULTS = 65_536;
    private static final int MAX_ARRAYS = 2_048;
    private static final int MAX_ARRAY_LENGTH = 256;

    private final Map<MethodNode, Optional<List<String>>> plans = new IdentityHashMap<>();
    private final Map<Object, ArrayValue> currentArrays = new IdentityHashMap<>();
    private final Map<ArrayValue, ArrayValue> internedArrays = new HashMap<>();
    private final Map<Key, Object> results = new HashMap<>();

    void resetHeap() {
        currentArrays.clear();
    }

    void arrayWritten(Object array) {
        currentArrays.remove(array);
    }

    Key key(String owner, MethodNode method, Object[] args, Map<String, Object> fields) {
        Optional<List<String>> reads = plans.computeIfAbsent(method, ignored -> readPlan(owner, method));
        if (reads.isEmpty() || fields == null) {
            return null;
        }
        List<Object> inputs = new ArrayList<>(args.length + reads.get().size());
        for (Object arg : args) {
            if (!addInput(inputs, arg)) {
                return null;
            }
        }
        for (String read : reads.get()) {
            if (!addInput(inputs, fields.get(read))) {
                return null;
            }
        }
        return new Key(method, inputs);
    }

    Object get(Key key) {
        return results.get(key);
    }

    void put(Key key, Object value) {
        if (results.size() < MAX_RESULTS && value instanceof Number) {
            results.put(key, value);
        }
    }

    private boolean addInput(List<Object> inputs, Object value) {
        if (value instanceof Number) {
            inputs.add(value);
            return true;
        }
        if (!(value instanceof int[] ints && ints.length <= MAX_ARRAY_LENGTH)
                && !(value instanceof long[] longs && longs.length <= MAX_ARRAY_LENGTH)) {
            return false;
        }
        ArrayValue snapshot = currentArrays.get(value);
        if (snapshot == null) {
            ArrayValue candidate = new ArrayValue(value);
            snapshot = internedArrays.get(candidate);
            if (snapshot == null) {
                if (internedArrays.size() >= MAX_ARRAYS) {
                    return false;
                }
                snapshot = candidate;
                internedArrays.put(snapshot, snapshot);
            }
            currentArrays.put(value, snapshot);
        }
        inputs.add(snapshot);
        return true;
    }

    private static Optional<List<String>> readPlan(String owner, MethodNode method) {
        int result = Type.getReturnType(method.desc).getSort();
        if ((method.access & ACC_STATIC) == 0 || (result != Type.INT && result != Type.LONG)
                || method.instructions.size() < 32) {
            return Optional.empty();
        }
        for (Type argument : Type.getArgumentTypes(method.desc)) {
            if (!isNumericInput(argument.getDescriptor())) {
                return Optional.empty();
            }
        }
        List<String> fields = new ArrayList<>();
        for (AbstractInsnNode insn : method.instructions) {
            switch (insn.getOpcode()) {
                case -1, NOP, ICONST_M1, ICONST_0, ICONST_1, ICONST_2, ICONST_3, ICONST_4, ICONST_5,
                        LCONST_0, LCONST_1, BIPUSH, SIPUSH, LDC, ILOAD, LLOAD, ALOAD, ISTORE, LSTORE,
                        ASTORE, IINC, IALOAD, LALOAD, ARRAYLENGTH, IADD, ISUB, IMUL, IDIV, IREM,
                        INEG, IAND, IOR, IXOR, ISHL, ISHR, IUSHR, LADD, LSUB, LMUL, LDIV, LREM,
                        LNEG, LAND, LOR, LXOR, LSHL, LSHR, LUSHR, LCMP, I2L, L2I, I2B, I2C, I2S,
                        POP, POP2, DUP, DUP_X1, DUP_X2, DUP2, DUP2_X1, DUP2_X2, SWAP,
                        GOTO, IFEQ, IFNE, IFLT, IFGE, IFGT, IFLE, IF_ICMPEQ, IF_ICMPNE,
                        IF_ICMPLT, IF_ICMPGE, IF_ICMPGT, IF_ICMPLE, TABLESWITCH, LOOKUPSWITCH,
                        IRETURN, LRETURN -> {
                }
                case GETSTATIC -> {
                    FieldInsnNode field = (FieldInsnNode) insn;
                    if (!field.owner.equals(owner) || !isNumericInput(field.desc)) {
                        return Optional.empty();
                    }
                    fields.add(MpcInterpreter.fieldKey(field.owner, field.name, field.desc));
                }
                default -> {
                    return Optional.empty();
                }
            }
        }
        return Optional.of(fields.stream().distinct().toList());
    }

    private static boolean isNumericInput(String descriptor) {
        return descriptor.equals("I") || descriptor.equals("J")
                || descriptor.equals("[I") || descriptor.equals("[J");
    }

    record Key(MethodNode method, List<Object> inputs) {
    }

    private static final class ArrayValue {
        private final Object values;
        private final int hash;

        private ArrayValue(Object array) {
            if (array instanceof int[] ints) {
                values = ints.clone();
                hash = Arrays.hashCode(ints);
            } else {
                long[] longs = (long[]) array;
                values = longs.clone();
                hash = Arrays.hashCode(longs);
            }
        }

        @Override
        public int hashCode() {
            return hash;
        }

        @Override
        public boolean equals(Object other) {
            if (!(other instanceof ArrayValue snapshot)) {
                return false;
            }
            if (values instanceof int[] ints && snapshot.values instanceof int[] otherInts) {
                return Arrays.equals(ints, otherInts);
            }
            return values instanceof long[] longs && snapshot.values instanceof long[] otherLongs
                    && Arrays.equals(longs, otherLongs);
        }
    }
}
