package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.IincInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.IntInsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.LookupSwitchInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.MultiANewArrayInsnNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.ArrayDeque;
import java.util.HashMap;
import java.util.Map;
import java.util.Optional;

public final class LocalConstantTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "local-constant-inline";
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
                    passChanges += transformMethod(context, method);
                }
            }
            total += passChanges;
        } while (passChanges > 0 && ++passes < 6);
        return total;
    }

    private int transformMethod(TransformContext context, MethodNode method) {
        State state = new State();
        Map<LabelNode, TargetInfo> targets = branchTargets(method);
        Map<LabelNode, Map<Integer, Object>> incomingLocals = new HashMap<>();
        Map<AbstractInsnNode, AbstractInsnNode> replacements = new HashMap<>();

        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof LabelNode label && targets.containsKey(label)) {
                restoreAtTarget(state, targets.get(label), incomingLocals.get(label), AsmHelper.previousReal(label));
            }

            int opcode = insn.getOpcode();
            if (opcode < 0) {
                continue;
            }

            Optional<Object> constant = AsmHelper.constantValue(insn);
            if (constant.isPresent()) {
                state.push(constant.get());
                continue;
            }

            if (insn instanceof VarInsnNode var) {
                handleVarInsn(state, replacements, var);
            } else if (insn instanceof IincInsnNode iinc) {
                Object value = state.locals.get(iinc.var);
                if (value instanceof Integer integer) {
                    state.locals.put(iinc.var, integer + iinc.incr);
                } else {
                    state.clearLocal(iinc.var, 1);
                }
            } else if (isIntBinary(opcode)) {
                Value right = state.pop1();
                Value left = state.pop1();
                state.push(binaryInt(opcode, left, right));
            } else if (isLongBinary(opcode)) {
                Value right = state.pop2();
                Value left = state.pop2();
                state.pushLong(binaryLong(opcode, left, right));
            } else if (opcode == LSHL || opcode == LSHR || opcode == LUSHR) {
                Value shift = state.pop1();
                Value value = state.pop2();
                state.pushLong(longShift(opcode, value, shift));
            } else if (opcode == INEG || opcode == LNEG || opcode == FNEG || opcode == DNEG) {
                Value value = popForUnary(state, opcode);
                state.push(negate(opcode, value));
            } else if (isPrimitiveConversion(opcode)) {
                Value value = popForConversion(state, opcode);
                state.push(convert(opcode, value));
            } else if (opcode == LCMP || opcode == FCMPL || opcode == FCMPG || opcode == DCMPL || opcode == DCMPG) {
                Value right = opcode == LCMP || opcode == DCMPL || opcode == DCMPG ? state.pop2() : state.pop1();
                Value left = opcode == LCMP || opcode == DCMPL || opcode == DCMPG ? state.pop2() : state.pop1();
                state.push(compare(opcode, left, right));
            } else if (opcode == DUP) {
                state.dup1();
            } else if (opcode == DUP2) {
                state.dup2();
            } else if (opcode == POP) {
                state.pop1();
            } else if (opcode == POP2) {
                state.pop2();
            } else if (opcode == SWAP) {
                state.swap();
            } else if (insn instanceof FieldInsnNode field) {
                handleFieldInsn(context, state, field);
            } else if (insn instanceof MethodInsnNode call) {
                handleMethodInsn(state, call);
            } else if (insn instanceof InvokeDynamicInsnNode indy) {
                handleInvokeDynamic(state, indy);
            } else if (insn instanceof TypeInsnNode typeInsn) {
                handleTypeInsn(state, typeInsn);
            } else if (insn instanceof IntInsnNode intInsn) {
                handleIntInsn(state, intInsn);
            } else if (opcode >= IALOAD && opcode <= SALOAD) {
                state.pop1();
                state.pop1();
                state.push(Value.unknown(slotSizeForArrayLoad(opcode)));
            } else if (opcode >= IASTORE && opcode <= SASTORE) {
                state.pop(slotSizeForArrayStoreValue(opcode));
                state.pop1();
                state.pop1();
            } else if (opcode == ARRAYLENGTH) {
                state.pop1();
                state.pushInt(null);
            } else if (opcode >= IRETURN && opcode <= RETURN || opcode == ATHROW) {
                state.clear();
            } else if (insn instanceof JumpInsnNode jump) {
                consumeJumpOperands(state, opcode);
                mergeIncoming(incomingLocals, jump.label, state.locals);
                if (opcode == GOTO || opcode == JSR) {
                    state.clear();
                } else {
                    state.stack.clear();
                }
            } else if (insn instanceof TableSwitchInsnNode tableSwitch) {
                state.pop1();
                mergeIncoming(incomingLocals, tableSwitch.dflt, state.locals);
                for (LabelNode label : tableSwitch.labels) {
                    mergeIncoming(incomingLocals, label, state.locals);
                }
                state.clear();
            } else if (insn instanceof LookupSwitchInsnNode lookupSwitch) {
                state.pop1();
                mergeIncoming(incomingLocals, lookupSwitch.dflt, state.locals);
                for (LabelNode label : lookupSwitch.labels) {
                    mergeIncoming(incomingLocals, label, state.locals);
                }
                state.clear();
            } else if (insn instanceof MultiANewArrayInsnNode multi) {
                for (int i = 0; i < multi.dims; i++) {
                    state.pop1();
                }
                state.push(Value.unknown(1));
            } else {
                state.stack.clear();
            }
        }

        for (Map.Entry<AbstractInsnNode, AbstractInsnNode> entry : replacements.entrySet()) {
            method.instructions.set(entry.getKey(), entry.getValue());
        }
        return replacements.size();
    }

    private static void handleVarInsn(State state,
                                      Map<AbstractInsnNode, AbstractInsnNode> replacements,
                                      VarInsnNode var) {
        int opcode = var.getOpcode();
        if (opcode == ILOAD || opcode == LLOAD || opcode == FLOAD || opcode == DLOAD) {
            Object known = state.locals.get(var.var);
            if (matchesLoad(opcode, known)) {
                replacements.put(var, AsmHelper.pushConstant(known));
                state.push(known);
            } else {
                state.push(Value.unknown(opcode == LLOAD || opcode == DLOAD ? 2 : 1));
            }
            return;
        }
        if (opcode == ISTORE || opcode == LSTORE || opcode == FSTORE || opcode == DSTORE) {
            Value value = opcode == LSTORE || opcode == DSTORE ? state.pop2() : state.pop1();
            int size = opcode == LSTORE || opcode == DSTORE ? 2 : 1;
            if (value.known() && matchesStore(opcode, value.constant())) {
                state.putLocal(var.var, size, value.constant());
            } else {
                state.clearLocal(var.var, size);
            }
            return;
        }
        if (opcode == ALOAD) {
            state.push(Value.unknown(1));
        } else if (opcode == ASTORE) {
            state.pop1();
            state.clearLocal(var.var, 1);
        } else if (opcode == RET) {
            state.clear();
        }
    }

    private static void handleFieldInsn(TransformContext context, State state, FieldInsnNode field) {
        switch (field.getOpcode()) {
            case GETSTATIC -> {
                Optional<Object> known = context.knownValues().getStatic(field.owner, field.name, field.desc);
                if (known.isPresent() && isPushableKnown(known.get())) {
                    state.push(known.get());
                } else {
                    state.push(Value.unknown(Type.getType(field.desc).getSize()));
                }
            }
            case PUTSTATIC -> state.pop(Type.getType(field.desc).getSize());
            case GETFIELD -> {
                state.pop1();
                state.push(Value.unknown(Type.getType(field.desc).getSize()));
            }
            case PUTFIELD -> {
                state.pop(Type.getType(field.desc).getSize());
                state.pop1();
            }
            default -> state.stack.clear();
        }
    }

    private static void handleMethodInsn(State state, MethodInsnNode call) {
        Type[] args = Type.getArgumentTypes(call.desc);
        for (int i = args.length - 1; i >= 0; i--) {
            state.pop(args[i].getSize());
        }
        if (call.getOpcode() != INVOKESTATIC) {
            state.pop1();
        }
        Type ret = Type.getReturnType(call.desc);
        if (ret.getSort() != Type.VOID) {
            state.push(Value.unknown(ret.getSize()));
        }
    }

    private static void handleInvokeDynamic(State state, InvokeDynamicInsnNode indy) {
        Type[] args = Type.getArgumentTypes(indy.desc);
        for (int i = args.length - 1; i >= 0; i--) {
            state.pop(args[i].getSize());
        }
        Type ret = Type.getReturnType(indy.desc);
        if (ret.getSort() != Type.VOID) {
            state.push(Value.unknown(ret.getSize()));
        }
    }

    private static void handleTypeInsn(State state, TypeInsnNode typeInsn) {
        switch (typeInsn.getOpcode()) {
            case NEW -> state.push(Value.unknown(1));
            case ANEWARRAY -> {
                state.pop1();
                state.push(Value.unknown(1));
            }
            case CHECKCAST -> {
            }
            case INSTANCEOF -> {
                state.pop1();
                state.pushInt(null);
            }
            default -> state.stack.clear();
        }
    }

    private static void handleIntInsn(State state, IntInsnNode intInsn) {
        if (intInsn.getOpcode() == NEWARRAY) {
            state.pop1();
            state.push(Value.unknown(1));
        } else {
            state.stack.clear();
        }
    }

    private static Map<LabelNode, TargetInfo> branchTargets(MethodNode method) {
        Map<AbstractInsnNode, Integer> indexes = new HashMap<>();
        AbstractInsnNode[] all = method.instructions.toArray();
        for (int i = 0; i < all.length; i++) {
            indexes.put(all[i], i);
        }

        Map<LabelNode, TargetInfo> labels = new HashMap<>();
        for (AbstractInsnNode insn : all) {
            if (insn instanceof JumpInsnNode jump) {
                addTarget(labels, jump.label, false, isBackward(indexes, insn, jump.label));
            } else if (insn instanceof TableSwitchInsnNode table) {
                addTarget(labels, table.dflt, false, isBackward(indexes, insn, table.dflt));
                for (LabelNode label : table.labels) {
                    addTarget(labels, label, false, isBackward(indexes, insn, label));
                }
            } else if (insn instanceof LookupSwitchInsnNode lookup) {
                addTarget(labels, lookup.dflt, false, isBackward(indexes, insn, lookup.dflt));
                for (LabelNode label : lookup.labels) {
                    addTarget(labels, label, false, isBackward(indexes, insn, label));
                }
            }
        }
        if (method.tryCatchBlocks != null) {
            method.tryCatchBlocks.forEach(handler -> addTarget(labels, handler.handler, true, false));
        }
        return labels;
    }

    private static boolean isBackward(Map<AbstractInsnNode, Integer> indexes, AbstractInsnNode source, LabelNode target) {
        Integer sourceIndex = indexes.get(source);
        Integer targetIndex = indexes.get(target);
        return sourceIndex != null && targetIndex != null && targetIndex <= sourceIndex;
    }

    private static void addTarget(Map<LabelNode, TargetInfo> labels, LabelNode label, boolean handler, boolean backward) {
        labels.merge(label, new TargetInfo(1, handler, backward),
                (left, right) -> new TargetInfo(left.count() + 1, left.handler() || right.handler(), left.backward() || right.backward()));
    }

    private static void restoreAtTarget(State state,
                                        TargetInfo info,
                                        Map<Integer, Object> incoming,
                                        AbstractInsnNode previous) {
        state.stack.clear();
        if (info.handler() || info.backward() || incoming == null) {
            state.locals.clear();
            return;
        }
        Map<Integer, Object> merged = new HashMap<>(incoming);
        if (fallsThrough(previous)) {
            merged = intersect(merged, state.locals);
        }
        state.locals.clear();
        state.locals.putAll(merged);
    }

    private static boolean fallsThrough(AbstractInsnNode previous) {
        if (previous == null) {
            return false;
        }
        int opcode = previous.getOpcode();
        return opcode != GOTO && opcode != JSR && opcode != RET && opcode != ATHROW
                && (opcode < IRETURN || opcode > RETURN)
                && !(previous instanceof TableSwitchInsnNode)
                && !(previous instanceof LookupSwitchInsnNode);
    }

    private static void mergeIncoming(Map<LabelNode, Map<Integer, Object>> incomingLocals,
                                      LabelNode label,
                                      Map<Integer, Object> locals) {
        Map<Integer, Object> snapshot = new HashMap<>(locals);
        incomingLocals.merge(label, snapshot, LocalConstantTransformer::intersect);
    }

    private static Map<Integer, Object> intersect(Map<Integer, Object> left, Map<Integer, Object> right) {
        Map<Integer, Object> result = new HashMap<>();
        for (Map.Entry<Integer, Object> entry : left.entrySet()) {
            Object other = right.get(entry.getKey());
            if (entry.getValue().equals(other)) {
                result.put(entry.getKey(), entry.getValue());
            }
        }
        return result;
    }

    private record TargetInfo(int count, boolean handler, boolean backward) {
    }

    private static void consumeJumpOperands(State state, int opcode) {
        if (opcode == GOTO || opcode == JSR) {
            return;
        }
        if (opcode == IFNULL || opcode == IFNONNULL) {
            state.pop1();
            return;
        }
        if (opcode >= IFEQ && opcode <= IFLE) {
            state.pop1();
            return;
        }
        if (opcode >= IF_ICMPEQ && opcode <= IF_ACMPNE) {
            state.pop1();
            state.pop1();
        }
    }

    private static Value popForUnary(State state, int opcode) {
        return opcode == LNEG || opcode == DNEG ? state.pop2() : state.pop1();
    }

    private static Value popForConversion(State state, int opcode) {
        return switch (opcode) {
            case L2I, L2F, L2D, D2I, D2L, D2F -> state.pop2();
            default -> state.pop1();
        };
    }

    private static boolean matchesLoad(int opcode, Object value) {
        return switch (opcode) {
            case ILOAD -> value instanceof Integer;
            case LLOAD -> value instanceof Long;
            case FLOAD -> value instanceof Float;
            case DLOAD -> value instanceof Double;
            default -> false;
        };
    }

    private static boolean matchesStore(int opcode, Object value) {
        return switch (opcode) {
            case ISTORE -> value instanceof Integer;
            case LSTORE -> value instanceof Long;
            case FSTORE -> value instanceof Float;
            case DSTORE -> value instanceof Double;
            default -> false;
        };
    }

    private static boolean isPushableKnown(Object value) {
        return value instanceof Integer || value instanceof Long || value instanceof Float || value instanceof Double
                || value instanceof String;
    }

    private static boolean isIntBinary(int opcode) {
        return opcode == IADD || opcode == ISUB || opcode == IMUL || opcode == IDIV || opcode == IREM
                || opcode == IAND || opcode == IOR || opcode == IXOR || opcode == ISHL || opcode == ISHR || opcode == IUSHR;
    }

    private static boolean isLongBinary(int opcode) {
        return opcode == LADD || opcode == LSUB || opcode == LMUL || opcode == LDIV || opcode == LREM
                || opcode == LAND || opcode == LOR || opcode == LXOR;
    }

    private static boolean isPrimitiveConversion(int opcode) {
        return opcode >= I2L && opcode <= I2S;
    }

    private static Value binaryInt(int opcode, Value left, Value right) {
        if (!left.known(Integer.class) || !right.known(Integer.class)) {
            return Value.unknown(1);
        }
        int l = (Integer) left.constant();
        int r = (Integer) right.constant();
        try {
            return switch (opcode) {
                case IADD -> Value.known(l + r);
                case ISUB -> Value.known(l - r);
                case IMUL -> Value.known(l * r);
                case IDIV -> r == 0 ? Value.unknown(1) : Value.known(l / r);
                case IREM -> r == 0 ? Value.unknown(1) : Value.known(l % r);
                case IAND -> Value.known(l & r);
                case IOR -> Value.known(l | r);
                case IXOR -> Value.known(l ^ r);
                case ISHL -> Value.known(l << r);
                case ISHR -> Value.known(l >> r);
                case IUSHR -> Value.known(l >>> r);
                default -> Value.unknown(1);
            };
        } catch (ArithmeticException ignored) {
            return Value.unknown(1);
        }
    }

    private static Value binaryLong(int opcode, Value left, Value right) {
        if (!left.known(Long.class) || !right.known(Long.class)) {
            return Value.unknown(2);
        }
        long l = (Long) left.constant();
        long r = (Long) right.constant();
        try {
            return switch (opcode) {
                case LADD -> Value.known(l + r);
                case LSUB -> Value.known(l - r);
                case LMUL -> Value.known(l * r);
                case LDIV -> r == 0L ? Value.unknown(2) : Value.known(l / r);
                case LREM -> r == 0L ? Value.unknown(2) : Value.known(l % r);
                case LAND -> Value.known(l & r);
                case LOR -> Value.known(l | r);
                case LXOR -> Value.known(l ^ r);
                default -> Value.unknown(2);
            };
        } catch (ArithmeticException ignored) {
            return Value.unknown(2);
        }
    }

    private static Value longShift(int opcode, Value value, Value shift) {
        if (!value.known(Long.class) || !shift.known(Integer.class)) {
            return Value.unknown(2);
        }
        long l = (Long) value.constant();
        int r = (Integer) shift.constant();
        return switch (opcode) {
            case LSHL -> Value.known(l << r);
            case LSHR -> Value.known(l >> r);
            default -> Value.known(l >>> r);
        };
    }

    private static Value negate(int opcode, Value value) {
        if (!value.known()) {
            return Value.unknown(opcode == LNEG || opcode == DNEG ? 2 : 1);
        }
        Object constant = value.constant();
        return switch (opcode) {
            case INEG -> constant instanceof Integer i ? Value.known(-i) : Value.unknown(1);
            case LNEG -> constant instanceof Long l ? Value.known(-l) : Value.unknown(2);
            case FNEG -> constant instanceof Float f ? Value.known(-f) : Value.unknown(1);
            case DNEG -> constant instanceof Double d ? Value.known(-d) : Value.unknown(2);
            default -> Value.unknown(1);
        };
    }

    private static Value convert(int opcode, Value value) {
        if (!value.known()) {
            return Value.unknown(opcode == I2L || opcode == I2D || opcode == F2L || opcode == F2D
                    || opcode == D2L || opcode == L2D ? 2 : 1);
        }
        Object constant = value.constant();
        return switch (opcode) {
            case I2L -> constant instanceof Integer i ? Value.known(i.longValue()) : Value.unknown(2);
            case I2F -> constant instanceof Integer i ? Value.known(i.floatValue()) : Value.unknown(1);
            case I2D -> constant instanceof Integer i ? Value.known(i.doubleValue()) : Value.unknown(2);
            case I2B -> constant instanceof Integer i ? Value.known((int) i.byteValue()) : Value.unknown(1);
            case I2C -> constant instanceof Integer i ? Value.known((int) (char) i.intValue()) : Value.unknown(1);
            case I2S -> constant instanceof Integer i ? Value.known((int) i.shortValue()) : Value.unknown(1);
            case L2I -> constant instanceof Long l ? Value.known(l.intValue()) : Value.unknown(1);
            case L2F -> constant instanceof Long l ? Value.known(l.floatValue()) : Value.unknown(1);
            case L2D -> constant instanceof Long l ? Value.known(l.doubleValue()) : Value.unknown(2);
            case F2I -> constant instanceof Float f ? Value.known(f.intValue()) : Value.unknown(1);
            case F2L -> constant instanceof Float f ? Value.known(f.longValue()) : Value.unknown(2);
            case F2D -> constant instanceof Float f ? Value.known(f.doubleValue()) : Value.unknown(2);
            case D2I -> constant instanceof Double d ? Value.known(d.intValue()) : Value.unknown(1);
            case D2L -> constant instanceof Double d ? Value.known(d.longValue()) : Value.unknown(2);
            case D2F -> constant instanceof Double d ? Value.known(d.floatValue()) : Value.unknown(1);
            default -> Value.unknown(1);
        };
    }

    private static Value compare(int opcode, Value left, Value right) {
        if (!left.known() || !right.known()) {
            return Value.unknown(1);
        }
        Object l = left.constant();
        Object r = right.constant();
        if (opcode == LCMP && l instanceof Long leftLong && r instanceof Long rightLong) {
            return Value.known(Long.compare(leftLong, rightLong));
        }
        if ((opcode == FCMPL || opcode == FCMPG) && l instanceof Float leftFloat && r instanceof Float rightFloat) {
            return Value.known(Float.compare(leftFloat, rightFloat));
        }
        if ((opcode == DCMPL || opcode == DCMPG) && l instanceof Double leftDouble && r instanceof Double rightDouble) {
            return Value.known(Double.compare(leftDouble, rightDouble));
        }
        return Value.unknown(1);
    }

    private static int slotSizeForArrayLoad(int opcode) {
        return opcode == LALOAD || opcode == DALOAD ? 2 : 1;
    }

    private static int slotSizeForArrayStoreValue(int opcode) {
        return opcode == LASTORE || opcode == DASTORE ? 2 : 1;
    }

    private record Value(Object constant, int size) {
        static Value known(Object constant) {
            return new Value(constant, constant instanceof Long || constant instanceof Double ? 2 : 1);
        }

        static Value unknown(int size) {
            return new Value(null, size);
        }

        boolean known() {
            return constant != null;
        }

        boolean known(Class<?> type) {
            return type.isInstance(constant);
        }
    }

    private static final class State {
        final Map<Integer, Object> locals = new HashMap<>();
        final ArrayDeque<Value> stack = new ArrayDeque<>();

        void clear() {
            locals.clear();
            stack.clear();
        }

        void putLocal(int local, int size, Object value) {
            clearLocal(local, size);
            locals.put(local, value);
        }

        void clearLocal(int local, int size) {
            locals.entrySet().removeIf(entry -> overlaps(entry.getKey(), slotSize(entry.getValue()), local, size));
        }

        void push(Object constant) {
            push(Value.known(constant));
        }

        void push(Value value) {
            stack.addLast(value);
        }

        void pushInt(Integer value) {
            push(value == null ? Value.unknown(1) : Value.known(value));
        }

        void pushLong(Value value) {
            push(value);
        }

        Value pop1() {
            return pop(1);
        }

        Value pop2() {
            return pop(2);
        }

        Value pop(int size) {
            if (stack.isEmpty()) {
                return Value.unknown(size);
            }
            Value value = stack.removeLast();
            if (value.size() == size) {
                return value;
            }
            return Value.unknown(size);
        }

        void dup1() {
            if (stack.isEmpty()) {
                stack.clear();
                return;
            }
            Value value = stack.peekLast();
            if (value.size() != 1) {
                stack.clear();
                return;
            }
            stack.addLast(value);
        }

        void dup2() {
            if (stack.isEmpty()) {
                stack.clear();
                return;
            }
            Value top = stack.peekLast();
            if (top.size() == 2) {
                stack.addLast(top);
                return;
            }
            Value first = stack.removeLast();
            if (stack.isEmpty()) {
                stack.clear();
                return;
            }
            Value second = stack.peekLast();
            stack.addLast(first);
            if (second.size() != 1) {
                stack.clear();
                return;
            }
            stack.addLast(second);
            stack.addLast(first);
        }

        void swap() {
            if (stack.size() < 2) {
                stack.clear();
                return;
            }
            Value first = stack.removeLast();
            Value second = stack.removeLast();
            if (first.size() != 1 || second.size() != 1) {
                stack.clear();
                return;
            }
            stack.addLast(first);
            stack.addLast(second);
        }
    }

    private static boolean overlaps(int firstSlot, int firstSize, int secondSlot, int secondSize) {
        return firstSlot < secondSlot + secondSize && secondSlot < firstSlot + firstSize;
    }

    private static int slotSize(Object value) {
        return value instanceof Long || value instanceof Double ? 2 : 1;
    }
}
