package dev.nhcm.util;

import dev.nhcm.analysis.ControlAccessor;
import dev.nhcm.core.TransformContext;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.IincInsnNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.LookupSwitchInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;
import org.objectweb.asm.tree.VarInsnNode;
import org.objectweb.asm.tree.analysis.Analyzer;
import org.objectweb.asm.tree.analysis.AnalyzerException;
import org.objectweb.asm.tree.analysis.BasicInterpreter;
import org.objectweb.asm.tree.analysis.BasicValue;
import org.objectweb.asm.tree.analysis.Frame;
import org.objectweb.asm.tree.analysis.SourceInterpreter;
import org.objectweb.asm.tree.analysis.SourceValue;

import java.util.IdentityHashMap;
import java.util.Map;
import java.util.Objects;
import java.util.Optional;

public final class ValueResolver implements Opcodes {
    private static final ThreadLocal<Map<MethodNode, Map<AbstractInsnNode, SourceValue>>> SOURCE_CACHE =
            ThreadLocal.withInitial(IdentityHashMap::new);

    private ValueResolver() {
    }

    public static void clearAnalysisCache() {
        SOURCE_CACHE.get().clear();
    }

    public static void invalidateAnalysis(MethodNode method) {
        SOURCE_CACHE.get().remove(method);
    }

    public static Arguments collectArguments(TransformContext context, MethodNode method, MethodInsnNode call, Type[] args) {
        Object[] values = new Object[args.length];
        AbstractInsnNode cursor = AsmHelper.previousReal(call);
        AbstractInsnNode first = null;
        for (int i = args.length - 1; i >= 0; i--) {
            Producer producer = readProducer(context, method, cursor, args[i], 0);
            if (producer == null || !producer.known()) {
                return null;
            }
            Object value = normalizeForType(producer.value(), args[i]);
            if (value == null && args[i].getSort() != Type.OBJECT && args[i].getSort() != Type.ARRAY) {
                return null;
            }
            values[i] = value;
            first = producer.firstInsn();
            cursor = AsmHelper.previousReal(producer.firstInsn());
        }
        return new Arguments(first, values);
    }

    public static Map<AbstractInsnNode, Frame<BasicValue>> analyzeNumericStack(
            TransformContext context, String owner, MethodNode method) {
        return analyzeNumericStack(context, owner, method, Map.of());
    }

    public static Map<AbstractInsnNode, Frame<BasicValue>> analyzeNumericStack(
            TransformContext context, String owner, MethodNode method, Map<Integer, Number> parameters) {
        return analyzeStack(context, owner, method, parameters, Map.of());
    }

    public static Map<AbstractInsnNode, Frame<BasicValue>> analyzeStack(
            TransformContext context, String owner, MethodNode method, Map<Integer, Number> parameters,
            Map<String, Object> controlFields) {
        try {
            Frame<BasicValue>[] frames = new Analyzer<>(
                    new NumericInterpreter(context, parameters, controlFields)).analyze(owner, method);
            Map<AbstractInsnNode, Frame<BasicValue>> byInstruction = new IdentityHashMap<>();
            int index = 0;
            for (AbstractInsnNode insn : method.instructions) {
                byInstruction.put(insn, frames[index++]);
            }
            return byInstruction;
        } catch (AnalyzerException | RuntimeException ignored) {
            return Map.of();
        }
    }

    public static Number numericStackValue(Frame<BasicValue> frame, int fromTop) {
        int index = frame == null ? -1 : frame.getStackSize() - 1 - fromTop;
        if (index >= 0 && frame.getStack(index) instanceof NumericValue value) {
            return value.constant;
        }
        return null;
    }

    public static Number numericLocalValue(Frame<BasicValue> frame, int slot) {
        if (frame != null && slot >= 0 && slot < frame.getLocals()
                && frame.getLocal(slot) instanceof NumericValue value) {
            return value.constant;
        }
        return null;
    }

    public static Map<AbstractInsnNode, Frame<BasicValue>> analyzeNumericStackOnProvenPaths(
            TransformContext context, String owner, MethodNode method, Map<Integer, Number> parameters) {
        return analyzeStackOnProvenPaths(context, owner, method, parameters, Map.of());
    }

    public static Map<AbstractInsnNode, Frame<BasicValue>> analyzeStackOnProvenPaths(
            TransformContext context, String owner, MethodNode method, Map<Integer, Number> parameters,
            Map<String, Object> controlFields) {
        MethodNode copy = new MethodNode(ASM9, method.access, method.name, method.desc,
                method.signature, method.exceptions == null ? null : method.exceptions.toArray(String[]::new));
        method.accept(copy);
        AbstractInsnNode[] original = method.instructions.toArray();
        AbstractInsnNode[] copies = copy.instructions.toArray();
        Map<AbstractInsnNode, Frame<BasicValue>> frames = analyzeStack(context, owner, copy, parameters, controlFields);
        for (int round = 0; round < 8; round++) {
            boolean changed = false;
            for (int i = 0; i < copies.length; i++) {
                if (!(copies[i] instanceof JumpInsnNode branch)) {
                    continue;
                }
                Boolean taken = branchTaken(branch.getOpcode(), frames.get(branch));
                if (taken == null) {
                    continue;
                }
                InsnNode discard = new InsnNode(branchOperands(branch.getOpcode()) == 2 ? POP2 : POP);
                copy.instructions.set(branch, discard);
                if (taken) {
                    copy.instructions.insert(discard, new JumpInsnNode(GOTO, branch.label));
                }
                copies[i] = discard;
                changed = true;
            }
            if (!changed) {
                break;
            }
            frames = analyzeStack(context, owner, copy, parameters, controlFields);
        }
        Map<AbstractInsnNode, Frame<BasicValue>> result = new IdentityHashMap<>();
        for (int i = 0; i < original.length; i++) {
            result.put(original[i], frames.get(copies[i]));
        }
        return result;
    }

    public enum ReferenceConstant { NULL }

    public static boolean isNullStackValue(Frame<BasicValue> frame, int fromTop) {
        int index = frame == null ? -1 : frame.getStackSize() - 1 - fromTop;
        return index >= 0 && BasicInterpreter.NULL_TYPE.equals(frame.getStack(index).getType());
    }

    public static int branchOperands(int opcode) {
        return opcode >= IF_ICMPEQ && opcode <= IF_ACMPNE ? 2 : 1;
    }

    public static Boolean branchTaken(int opcode, Frame<BasicValue> frame) {
        if (opcode == IFNULL || opcode == IFNONNULL) {
            return isNullStackValue(frame, 0) ? opcode == IFNULL : null;
        }
        if (opcode >= IFEQ && opcode <= IFLE && numericStackValue(frame, 0) instanceof Integer value) {
            return compareInt(opcode - IFEQ, value, 0);
        }
        if (opcode >= IF_ICMPEQ && opcode <= IF_ICMPLE
                && numericStackValue(frame, 1) instanceof Integer left
                && numericStackValue(frame, 0) instanceof Integer right) {
            return compareInt(opcode - IF_ICMPEQ, left, right);
        }
        return null;
    }

    private static boolean compareInt(int comparison, int left, int right) {
        return switch (comparison) {
            case 0 -> left == right;
            case 1 -> left != right;
            case 2 -> left < right;
            case 3 -> left >= right;
            case 4 -> left > right;
            default -> left <= right;
        };
    }

    private static final class NumericInterpreter extends BasicInterpreter {
        private final TransformContext context;
        private final Map<Integer, Number> parameters;
        private final Map<String, Object> controlFields;

        NumericInterpreter(TransformContext context, Map<Integer, Number> parameters,
                           Map<String, Object> controlFields) {
            super(ASM9);
            this.context = context;
            this.parameters = parameters;
            this.controlFields = controlFields;
        }

        @Override
        public BasicValue newValue(Type type) {
            return withConstant(super.newValue(type), null);
        }

        @Override
        public BasicValue newParameterValue(boolean instance, int local, Type type) {
            return withConstant(super.newParameterValue(instance, local, type), parameters.get(local));
        }

        @Override
        public BasicValue newOperation(AbstractInsnNode insn) throws AnalyzerException {
            BasicValue value = super.newOperation(insn);
            if (insn.getOpcode() == ACONST_NULL) {
                return new NumericValue(NULL_TYPE, null);
            }
            Object constant = AsmHelper.constantValue(insn).orElse(null);
            if (insn instanceof FieldInsnNode field && field.getOpcode() == GETSTATIC
                    && !context.isFieldExcluded(field.owner, field.name, field.desc)) {
                Object control = controlFields.get(dev.nhcm.analysis.ReferenceCounter.fieldKey(
                        field.owner, field.name, field.desc));
                if (control == ReferenceConstant.NULL) {
                    return new NumericValue(NULL_TYPE, null);
                }
                constant = control != null ? control
                        : context.knownValues().getStatic(field.owner, field.name, field.desc).orElse(null);
            }
            return withConstant(value, constant);
        }

        @Override
        public BasicValue unaryOperation(AbstractInsnNode insn, BasicValue input) throws AnalyzerException {
            BasicValue value = super.unaryOperation(insn, input);
            if (!(input instanceof NumericValue numeric) || numeric.constant == null) {
                return withConstant(value, null);
            }
            int opcode = insn.getOpcode();
            Object result = switch (opcode) {
                case IINC -> numeric.constant.intValue() + ((IincInsnNode) insn).incr;
                case INEG, LNEG, FNEG, DNEG -> negate(opcode, numeric.constant);
                default -> isPrimitiveConversion(opcode) ? convert(opcode, numeric.constant) : null;
            };
            return withConstant(value, result);
        }

        @Override
        public BasicValue binaryOperation(AbstractInsnNode insn, BasicValue left, BasicValue right)
                throws AnalyzerException {
            BasicValue value = super.binaryOperation(insn, left, right);
            if (value == null || value.getType() == null
                    || !(left instanceof NumericValue a) || a.constant == null
                    || !(right instanceof NumericValue b) || b.constant == null) {
                return withConstant(value, null);
            }
            int opcode = insn.getOpcode();
            Object result = opcode == LCMP ? Long.compare(a.constant.longValue(), b.constant.longValue())
                    : foldBinary(opcode, a.constant, b.constant);
            return withConstant(value, result);
        }

        @Override
        public BasicValue naryOperation(AbstractInsnNode insn, java.util.List<? extends BasicValue> inputs)
                throws AnalyzerException {
            BasicValue value = super.naryOperation(insn, inputs);
            if (!controlFields.isEmpty() && insn instanceof MethodInsnNode call
                    && call.getOpcode() == INVOKESTATIC && call.desc.startsWith("()")) {
                ControlAccessor accessor = ControlAccessor.find(context, call);
                if (accessor != null) {
                    Object assumed = accessor.apply(controlFields.get(accessor.fieldKey()));
                    if (assumed == ReferenceConstant.NULL) {
                        return new NumericValue(NULL_TYPE, null);
                    }
                    return withConstant(value, assumed);
                }
            }
            return withConstant(value, null);
        }

        @Override
        public BasicValue merge(BasicValue left, BasicValue right) {
            if (left.equals(right)) {
                return left;
            }
            Type merged = Objects.equals(left.getType(), right.getType()) ? left.getType()
                    : left.isReference() && right.isReference() ? BasicValue.REFERENCE_VALUE.getType() : null;
            return new NumericValue(merged, null);
        }

        private static BasicValue withConstant(BasicValue value, Object constant) {
            if (value == null) {
                return null;
            }
            Type type = value.getType();
            Number numeric = type != null && type.getSort() >= Type.INT && type.getSort() <= Type.DOUBLE
                    && constant instanceof Number number ? number : null;
            return new NumericValue(type, numeric);
        }
    }

    private static final class NumericValue extends BasicValue {
        private final Number constant;

        NumericValue(Type type, Number constant) {
            super(type);
            this.constant = constant;
        }

        @Override
        public boolean equals(Object other) {
            return other instanceof NumericValue numeric
                    && Objects.equals(getType(), numeric.getType()) && Objects.equals(constant, numeric.constant);
        }

        @Override
        public int hashCode() {
            return Objects.hash(getType(), constant);
        }
    }

    public static Producer readProducer(TransformContext context,
                                        MethodNode method,
                                        AbstractInsnNode last,
                                        Type expected,
                                        int depth) {
        if (last == null || depth > 14) {
            return null;
        }

        int opcode = last.getOpcode();
        if ((opcode == DUP && expected.getSize() == 1) || (opcode == DUP2 && expected.getSize() == 2)) {
            Producer source = readProducer(context, method, AsmHelper.previousReal(last), expected, depth + 1);
            if (source == null) {
                return null;
            }
            return new Producer(last, last, normalizeForType(source.value(), expected), source.known());
        }

        Optional<?> direct = directConstant(last, expected);
        if (direct.isPresent()) {
            return new Producer(last, last, normalizeForType(direct.get(), expected), true);
        }

        if (last instanceof VarInsnNode var && isLoadForType(var.getOpcode(), expected)) {
            Producer local = findLocalProducer(context, method, var, expected, depth + 1);
            if (local != null && local.known()) {
                return new Producer(var, var, normalizeForType(local.value(), expected), true);
            }
            return new Producer(var, var, null, false);
        }

        if (last instanceof FieldInsnNode field && field.getOpcode() == GETSTATIC) {
            Optional<Object> known = context.knownValues().getStatic(field.owner, field.name, field.desc);
            if (known.isPresent()) {
                Object value = normalizeForType(known.get(), expected);
                return new Producer(last, last, value, value != null);
            }
            return new Producer(last, last, null, false);
        }

        if (isBinaryForType(opcode, expected)) {
            Type rightType = rightTypeForBinary(opcode, expected);
            Producer right = readProducer(context, method, AsmHelper.previousReal(last), rightType, depth + 1);
            if (right == null) {
                return null;
            }
            Type leftType = leftTypeForBinary(opcode, expected);
            Producer left = readProducer(context, method, AsmHelper.previousReal(right.firstInsn()), leftType, depth + 1);
            if (left == null) {
                return null;
            }
            Object value = foldBinary(opcode, left.value(), right.value());
            return new Producer(left.firstInsn(), last, normalizeForType(value, expected), value != null);
        }

        if (isPrimitiveConversion(opcode)) {
            Type input = conversionInputType(opcode);
            Type output = conversionOutputType(opcode);
            if (output.getSort() == expected.getSort() || isIntLike(output) && isIntLike(expected)) {
                Producer producer = readProducer(context, method, AsmHelper.previousReal(last), input, depth + 1);
                if (producer == null) {
                    return null;
                }
                Object value = convert(opcode, producer.value());
                return new Producer(producer.firstInsn(), last, normalizeForType(value, expected), value != null);
            }
        }

        if (opcode == INEG || opcode == LNEG || opcode == FNEG || opcode == DNEG) {
            Type input = switch (opcode) {
                case LNEG -> Type.LONG_TYPE;
                case FNEG -> Type.FLOAT_TYPE;
                case DNEG -> Type.DOUBLE_TYPE;
                default -> Type.INT_TYPE;
            };
            Producer producer = readProducer(context, method, AsmHelper.previousReal(last), input, depth + 1);
            if (producer == null) {
                return null;
            }
            Object value = negate(opcode, producer.value());
            return new Producer(producer.firstInsn(), last, normalizeForType(value, expected), value != null);
        }

        return null;
    }

    private static Producer findLocalProducer(TransformContext context,
                                              MethodNode method,
                                              VarInsnNode load,
                                              Type expected,
                                              int depth) {
        for (AbstractInsnNode cursor = load.getPrevious(); cursor != null; cursor = cursor.getPrevious()) {
            if (cursor instanceof LabelNode
                    || cursor instanceof JumpInsnNode
                    || cursor instanceof TableSwitchInsnNode
                    || cursor instanceof LookupSwitchInsnNode) {
                break;
            }
            if (cursor instanceof IincInsnNode iinc && iinc.var == load.var) {
                return null;
            }
            if (cursor instanceof VarInsnNode store
                    && storeSize(store.getOpcode()) > 0
                    && rangesOverlap(load.var, expected.getSize(),
                    store.var, storeSize(store.getOpcode()))) {
                if (store.var != load.var || !isStoreForType(store.getOpcode(), expected)) {
                    return null;
                }
                return readProducer(context, method, AsmHelper.previousReal(store), expected, depth + 1);
            }
        }
        SourceValue source = sourceAt(method, load);
        if (source != null && source.insns != null && source.insns.size() == 1) {
            AbstractInsnNode producer = source.insns.iterator().next();
            if (method.instructions.indexOf(producer) >= 0 && producer != load) {
                if (producer instanceof VarInsnNode store
                        && store.var == load.var
                        && isStoreForType(store.getOpcode(), expected)) {
                    producer = AsmHelper.previousReal(store);
                }
                Producer resolved = readProducer(context, method, producer, expected, depth + 1);
                if (resolved != null && resolved.known()) {
                    return resolved;
                }
            }
        }
        VarInsnNode uniqueStore = findUniqueNonParameterStore(method, load, expected);
        return uniqueStore == null
                ? null
                : readProducer(context, method, AsmHelper.previousReal(uniqueStore), expected, depth + 1);
    }

    private static VarInsnNode findUniqueNonParameterStore(MethodNode method,
                                                            VarInsnNode load,
                                                            Type expected) {
        if (isParameterSlot(method, load.var)) {
            return null;
        }
        int expectedSize = expected.getSize();
        VarInsnNode candidate = null;
        int loadIndex = method.instructions.indexOf(load);
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof IincInsnNode iinc
                    && rangesOverlap(load.var, expectedSize, iinc.var, 1)) {
                return null;
            }
            if (!(insn instanceof VarInsnNode variable)) {
                continue;
            }
            int storeSize = storeSize(variable.getOpcode());
            if (storeSize == 0
                    || !rangesOverlap(load.var, expectedSize, variable.var, storeSize)) {
                continue;
            }
            if (variable.var != load.var || !isStoreForType(variable.getOpcode(), expected)) {
                return null;
            }
            if (candidate != null || method.instructions.indexOf(variable) >= loadIndex) {
                return null;
            }
            candidate = variable;
        }
        return candidate;
    }

    private static boolean isParameterSlot(MethodNode method, int local) {
        int cursor = (method.access & ACC_STATIC) == 0 ? 1 : 0;
        if ((method.access & ACC_STATIC) == 0 && local == 0) {
            return true;
        }
        for (Type argument : Type.getArgumentTypes(method.desc)) {
            if (local >= cursor && local < cursor + argument.getSize()) {
                return true;
            }
            cursor += argument.getSize();
        }
        return false;
    }

    private static int storeSize(int opcode) {
        return switch (opcode) {
            case ISTORE, FSTORE, ASTORE -> 1;
            case LSTORE, DSTORE -> 2;
            default -> 0;
        };
    }

    private static boolean rangesOverlap(int firstStart, int firstSize, int secondStart, int secondSize) {
        return firstStart < secondStart + secondSize && secondStart < firstStart + firstSize;
    }

    private static SourceValue sourceAt(MethodNode method, VarInsnNode load) {
        Map<AbstractInsnNode, SourceValue> sources = SOURCE_CACHE.get().computeIfAbsent(
                method, ValueResolver::analyzeLocalSources);
        return sources.get(load);
    }

    private static Map<AbstractInsnNode, SourceValue> analyzeLocalSources(MethodNode method) {
        Map<AbstractInsnNode, SourceValue> result = new IdentityHashMap<>();
        try {
            Analyzer<SourceValue> analyzer = new Analyzer<>(new ParameterAwareSourceInterpreter());
            Frame<SourceValue>[] frames = analyzer.analyze("dev/nhcm/analysis/ValueOwner", method);
            AbstractInsnNode[] insns = method.instructions.toArray();
            for (int index = 0; index < insns.length; index++) {
                if (!(insns[index] instanceof VarInsnNode variable)
                        || frames[index] == null
                        || variable.var >= frames[index].getLocals()) {
                    continue;
                }
                result.put(variable, frames[index].getLocal(variable.var));
            }
        } catch (AnalyzerException | RuntimeException ignored) {
            return Map.of();
        }
        return result;
    }

    private static final class ParameterAwareSourceInterpreter extends SourceInterpreter {
        private ParameterAwareSourceInterpreter() {
            super(ASM9);
        }

        @Override
        public SourceValue newParameterValue(boolean isInstanceMethod, int local, Type type) {
            int size = type == null ? 1 : type.getSize();
            return new SourceValue(size, new InsnNode(NOP));
        }
    }

    private static Optional<?> directConstant(AbstractInsnNode insn, Type type) {
        return switch (type.getSort()) {
            case Type.BOOLEAN, Type.BYTE, Type.CHAR, Type.SHORT, Type.INT -> AsmHelper.intValue(insn);
            case Type.LONG -> AsmHelper.longValue(insn);
            case Type.FLOAT -> AsmHelper.floatValue(insn);
            case Type.DOUBLE -> AsmHelper.doubleValue(insn);
            case Type.OBJECT -> objectConstant(insn, type);
            default -> Optional.empty();
        };
    }

    private static Optional<?> objectConstant(AbstractInsnNode insn, Type type) {
        if (insn instanceof LdcInsnNode ldc) {
            if (type.getInternalName().equals("java/lang/String") && ldc.cst instanceof String) {
                return Optional.of(ldc.cst);
            }
            if (type.getInternalName().equals("java/lang/Class") && ldc.cst instanceof Type) {
                return Optional.of(ldc.cst);
            }
        }
        return Optional.empty();
    }

    private static Object normalizeForType(Object value, Type type) {
        if (value == null) {
            return null;
        }
        return switch (type.getSort()) {
            case Type.BOOLEAN -> value instanceof Boolean bool ? (bool ? 1 : 0) : ((Number) value).intValue() & 1;
            case Type.BYTE -> value instanceof Number number ? (int) number.byteValue() : null;
            case Type.CHAR -> value instanceof Character character ? (int) character : value instanceof Number number ? (int) (char) number.intValue() : null;
            case Type.SHORT -> value instanceof Number number ? (int) number.shortValue() : null;
            case Type.INT -> value instanceof Number number ? number.intValue() : null;
            case Type.LONG -> value instanceof Number number ? number.longValue() : null;
            case Type.FLOAT -> value instanceof Number number ? number.floatValue() : null;
            case Type.DOUBLE -> value instanceof Number number ? number.doubleValue() : null;
            case Type.OBJECT -> value;
            default -> null;
        };
    }

    private static boolean isLoadForType(int opcode, Type type) {
        return switch (type.getSort()) {
            case Type.BOOLEAN, Type.BYTE, Type.CHAR, Type.SHORT, Type.INT -> opcode == ILOAD;
            case Type.LONG -> opcode == LLOAD;
            case Type.FLOAT -> opcode == FLOAD;
            case Type.DOUBLE -> opcode == DLOAD;
            default -> false;
        };
    }

    private static boolean isStoreForType(int opcode, Type type) {
        return switch (type.getSort()) {
            case Type.BOOLEAN, Type.BYTE, Type.CHAR, Type.SHORT, Type.INT -> opcode == ISTORE;
            case Type.LONG -> opcode == LSTORE;
            case Type.FLOAT -> opcode == FSTORE;
            case Type.DOUBLE -> opcode == DSTORE;
            default -> false;
        };
    }

    private static boolean isBinaryForType(int opcode, Type expectedOutput) {
        return switch (expectedOutput.getSort()) {
            case Type.LONG -> opcode == LADD || opcode == LSUB || opcode == LMUL || opcode == LDIV || opcode == LREM
                    || opcode == LAND || opcode == LOR || opcode == LXOR || opcode == LSHL || opcode == LSHR || opcode == LUSHR;
            case Type.FLOAT -> opcode == FADD || opcode == FSUB || opcode == FMUL || opcode == FDIV || opcode == FREM;
            case Type.DOUBLE -> opcode == DADD || opcode == DSUB || opcode == DMUL || opcode == DDIV || opcode == DREM;
            default -> opcode == IADD || opcode == ISUB || opcode == IMUL || opcode == IDIV || opcode == IREM
                    || opcode == IAND || opcode == IOR || opcode == IXOR || opcode == ISHL || opcode == ISHR || opcode == IUSHR;
        };
    }

    private static Type leftTypeForBinary(int opcode, Type expectedOutput) {
        if (opcode == LSHL || opcode == LSHR || opcode == LUSHR) {
            return Type.LONG_TYPE;
        }
        return expectedOutput;
    }

    private static Type rightTypeForBinary(int opcode, Type expectedOutput) {
        if (opcode == LSHL || opcode == LSHR || opcode == LUSHR) {
            return Type.INT_TYPE;
        }
        return expectedOutput;
    }

    private static Object foldBinary(int opcode, Object left, Object right) {
        if (left == null || right == null) {
            return null;
        }
        try {
            return switch (opcode) {
                case IADD -> ((Number) left).intValue() + ((Number) right).intValue();
                case ISUB -> ((Number) left).intValue() - ((Number) right).intValue();
                case IMUL -> ((Number) left).intValue() * ((Number) right).intValue();
                case IDIV -> ((Number) right).intValue() == 0 ? null : ((Number) left).intValue() / ((Number) right).intValue();
                case IREM -> ((Number) right).intValue() == 0 ? null : ((Number) left).intValue() % ((Number) right).intValue();
                case IAND -> ((Number) left).intValue() & ((Number) right).intValue();
                case IOR -> ((Number) left).intValue() | ((Number) right).intValue();
                case IXOR -> ((Number) left).intValue() ^ ((Number) right).intValue();
                case ISHL -> ((Number) left).intValue() << ((Number) right).intValue();
                case ISHR -> ((Number) left).intValue() >> ((Number) right).intValue();
                case IUSHR -> ((Number) left).intValue() >>> ((Number) right).intValue();
                case LADD -> ((Number) left).longValue() + ((Number) right).longValue();
                case LSUB -> ((Number) left).longValue() - ((Number) right).longValue();
                case LMUL -> ((Number) left).longValue() * ((Number) right).longValue();
                case LDIV -> ((Number) right).longValue() == 0L ? null : ((Number) left).longValue() / ((Number) right).longValue();
                case LREM -> ((Number) right).longValue() == 0L ? null : ((Number) left).longValue() % ((Number) right).longValue();
                case LAND -> ((Number) left).longValue() & ((Number) right).longValue();
                case LOR -> ((Number) left).longValue() | ((Number) right).longValue();
                case LXOR -> ((Number) left).longValue() ^ ((Number) right).longValue();
                case LSHL -> ((Number) left).longValue() << ((Number) right).intValue();
                case LSHR -> ((Number) left).longValue() >> ((Number) right).intValue();
                case LUSHR -> ((Number) left).longValue() >>> ((Number) right).intValue();
                case FADD -> ((Number) left).floatValue() + ((Number) right).floatValue();
                case FSUB -> ((Number) left).floatValue() - ((Number) right).floatValue();
                case FMUL -> ((Number) left).floatValue() * ((Number) right).floatValue();
                case FDIV -> ((Number) left).floatValue() / ((Number) right).floatValue();
                case FREM -> ((Number) left).floatValue() % ((Number) right).floatValue();
                case DADD -> ((Number) left).doubleValue() + ((Number) right).doubleValue();
                case DSUB -> ((Number) left).doubleValue() - ((Number) right).doubleValue();
                case DMUL -> ((Number) left).doubleValue() * ((Number) right).doubleValue();
                case DDIV -> ((Number) left).doubleValue() / ((Number) right).doubleValue();
                case DREM -> ((Number) left).doubleValue() % ((Number) right).doubleValue();
                default -> null;
            };
        } catch (ArithmeticException ignored) {
            return null;
        }
    }

    private static boolean isPrimitiveConversion(int opcode) {
        return opcode >= I2L && opcode <= I2S;
    }

    private static Type conversionInputType(int opcode) {
        return switch (opcode) {
            case I2L, I2F, I2D, I2B, I2C, I2S -> Type.INT_TYPE;
            case L2I, L2F, L2D -> Type.LONG_TYPE;
            case F2I, F2L, F2D -> Type.FLOAT_TYPE;
            case D2I, D2L, D2F -> Type.DOUBLE_TYPE;
            default -> Type.VOID_TYPE;
        };
    }

    private static Type conversionOutputType(int opcode) {
        return switch (opcode) {
            case I2L, F2L, D2L -> Type.LONG_TYPE;
            case I2F, L2F, D2F -> Type.FLOAT_TYPE;
            case I2D, L2D, F2D -> Type.DOUBLE_TYPE;
            default -> Type.INT_TYPE;
        };
    }

    private static Object convert(int opcode, Object value) {
        if (value == null) {
            return null;
        }
        Number number = value instanceof Character character ? (int) character : (Number) value;
        return switch (opcode) {
            case I2L -> number.longValue();
            case I2F -> number.floatValue();
            case I2D -> number.doubleValue();
            case I2B -> (int) number.byteValue();
            case I2C -> (int) (char) number.intValue();
            case I2S -> (int) number.shortValue();
            case L2I -> number.intValue();
            case L2F -> number.floatValue();
            case L2D -> number.doubleValue();
            case F2I -> number.intValue();
            case F2L -> number.longValue();
            case F2D -> number.doubleValue();
            case D2I -> number.intValue();
            case D2L -> number.longValue();
            case D2F -> number.floatValue();
            default -> null;
        };
    }

    private static Object negate(int opcode, Object value) {
        if (value == null) {
            return null;
        }
        return switch (opcode) {
            case INEG -> -((Number) value).intValue();
            case LNEG -> -((Number) value).longValue();
            case FNEG -> -((Number) value).floatValue();
            case DNEG -> -((Number) value).doubleValue();
            default -> null;
        };
    }

    private static boolean isIntLike(Type type) {
        return switch (type.getSort()) {
            case Type.BOOLEAN, Type.BYTE, Type.CHAR, Type.SHORT, Type.INT -> true;
            default -> false;
        };
    }

    public record Producer(AbstractInsnNode firstInsn, AbstractInsnNode lastInsn, Object value, boolean known) {
    }

    public record Arguments(AbstractInsnNode firstInsn, Object[] values) {
    }
}
