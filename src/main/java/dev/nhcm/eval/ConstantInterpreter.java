package dev.nhcm.eval;

import dev.nhcm.core.TransformContext;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.*;

import javax.crypto.Cipher;
import javax.crypto.SecretKeyFactory;
import javax.crypto.spec.DESKeySpec;
import javax.crypto.spec.IvParameterSpec;
import java.nio.charset.Charset;
import java.nio.charset.StandardCharsets;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

public final class ConstantInterpreter implements Opcodes {
    private static final Object UNKNOWN = new Object();

    private final TransformContext context;
    private final int maxSteps;
    private final MpcInterpreter mpc;
    private final DesRegion des;

    public ConstantInterpreter(TransformContext context) {
        this(context, 200_000);
    }

    public ConstantInterpreter(TransformContext context, int maxSteps) {
        this.context = context;
        this.maxSteps = maxSteps;
        this.mpc = null;
        this.des = null;
    }

    ConstantInterpreter(TransformContext context, MpcInterpreter mpc) {
        this.context = context;
        this.maxSteps = Integer.MAX_VALUE;
        this.mpc = mpc;
        this.des = null;
    }

    private ConstantInterpreter(TransformContext context, DesRegion des) {
        this.context = context;
        this.maxSteps = 100_000;
        this.mpc = null;
        this.des = des;
    }

    public static Optional<Map<String, Object>> evaluateDesRegion(TransformContext context,
                                                                  ClassNode owner, MethodNode fragment,
                                                                  Map<Integer, Number> locals,
                                                                  Map<String, Object> constants,
                                                                  Set<MethodNode> decoders) {
        DesRegion region = new DesRegion(fragment, locals, constants, decoders);
        Result result = new ConstantInterpreter(context, region)
                .execute(owner, fragment, new Object[0], false);
        if (!result.completed || region.writes.values().stream().anyMatch(value -> !region.canEmit(value))) {
            return Optional.empty();
        }
        Set<Object> arrays = java.util.Collections.newSetFromMap(new IdentityHashMap<>());
        for (Object value : region.writes.values()) {
            if (value != null && value.getClass().isArray() && !arrays.add(value)) {
                return Optional.empty();
            }
        }
        return Optional.of(region.writes);
    }

    public Result executeStaticInitializer(ClassNode owner) {
        MethodNode clinit = null;
        for (MethodNode method : owner.methods) {
            if (method.name.equals("<clinit>") && method.desc.equals("()V")) {
                clinit = method;
                break;
            }
        }
        if (clinit == null) {
            return Result.empty(false);
        }
        return execute(owner, clinit, new Object[0], true);
    }

    public Result executeMethod(ClassNode owner, MethodNode method, Object[] args) {
        return execute(owner, method, args, false);
    }

    private Result executeMethod(ClassNode owner, MethodNode method, Object[] args, boolean allowStaticWrites) {
        return execute(owner, method, args, allowStaticWrites);
    }

    private Result execute(ClassNode owner, MethodNode method, Object[] args, boolean allowStaticWrites) {
        return execute(owner, method, null, args, allowStaticWrites);
    }

    Result execute(ClassNode owner, MethodNode method, Object receiver, Object[] args, boolean allowStaticWrites) {
        State state = new State(owner, method, allowStaticWrites);
        if (des != null && des.entry == method) {
            des.locals.forEach((slot, value) -> state.locals[slot] = value);
        }
        int local = ((method.access & ACC_STATIC) == 0) ? 1 : 0;
        if (local == 1 && mpc != null) {
            state.locals[0] = receiver;
        }
        for (Object arg : args) {
            state.locals[local] = normalize(arg);
            local += slotSize(arg);
        }

        Code code = mpc == null ? new Code(method) : mpc.code(method);
        AbstractInsnNode[] insns = code.instructions;
        Map<AbstractInsnNode, Integer> indexes = code.indexes;

        int pc = 0;
        int steps = 0;
        try {
            while (pc >= 0 && pc < insns.length && steps++ < maxSteps) {
                if (mpc != null) {
                    mpc.step();
                }
                if (des != null && --des.steps < 0) {
                    stop();
                }
                AbstractInsnNode insn = insns[pc];
                int next = pc + 1;
                int opcode = insn.getOpcode();
                if (opcode < 0) {
                    pc = next;
                    continue;
                }

                switch (opcode) {
                    case NOP -> {
                    }
                    case ACONST_NULL -> state.push(null);
                    case ICONST_M1, ICONST_0, ICONST_1, ICONST_2, ICONST_3, ICONST_4, ICONST_5 ->
                            state.push(opcode - ICONST_0);
                    case LCONST_0 -> state.push(0L);
                    case LCONST_1 -> state.push(1L);
                    case FCONST_0 -> state.push(0.0f);
                    case FCONST_1 -> state.push(1.0f);
                    case FCONST_2 -> state.push(2.0f);
                    case DCONST_0 -> state.push(0.0d);
                    case DCONST_1 -> state.push(1.0d);
                    case BIPUSH, SIPUSH -> state.push(((IntInsnNode) insn).operand);
                    case LDC -> {
                        Object constant = ((LdcInsnNode) insn).cst;
                        if (des != null) {
                            if (constant instanceof String string) {
                                constant = des.intern(string);
                            } else if (!(constant instanceof Number)) {
                                stop();
                            }
                        }
                        state.push(mpc == null ? constant : mpc.literal(constant));
                    }
                    case ILOAD, FLOAD, ALOAD, LLOAD, DLOAD -> state.push(state.locals[((VarInsnNode) insn).var]);
                    case ISTORE, FSTORE, ASTORE, LSTORE, DSTORE -> state.locals[((VarInsnNode) insn).var] = state.pop();
                    case IINC -> {
                        IincInsnNode iinc = (IincInsnNode) insn;
                        Object value = state.locals[iinc.var];
                        if (!(value instanceof Integer)) {
                            stop();
                        }
                        state.locals[iinc.var] = (Integer) value + iinc.incr;
                    }
                    case POP -> state.pop();
                    case POP2 -> state.popSlots(2);
                    case DUP -> state.dup();
                    case DUP_X1 -> state.dupX1();
                    case DUP_X2 -> state.dupX2();
                    case DUP2 -> state.dup2();
                    case DUP2_X1 -> state.dup2X1();
                    case DUP2_X2 -> state.dup2X2();
                    case SWAP -> state.swap();
                    case IADD, ISUB, IMUL, IDIV, IREM, IAND, IOR, IXOR, ISHL, ISHR, IUSHR ->
                            state.push(intOp(opcode, state.popInt(), state.popInt()));
                    case LADD, LSUB, LMUL, LDIV, LREM, LAND, LOR, LXOR ->
                            state.push(longOp(opcode, state.popLong(), state.popLong()));
                    case LSHL, LSHR, LUSHR -> {
                        int shift = state.popInt();
                        long value = state.popLong();
                        state.push(longShift(opcode, value, shift));
                    }
                    case INEG -> state.push(-state.popInt());
                    case LNEG -> state.push(-state.popLong());
                    case LCMP -> {
                        long right = state.popLong();
                        state.push(Long.compare(state.popLong(), right));
                    }
                    case I2L -> state.push((long) state.popInt());
                    case I2B -> state.push((int) (byte) state.popInt());
                    case I2C -> state.push((int) (char) state.popInt());
                    case I2S -> state.push((int) (short) state.popInt());
                    case L2I -> state.push((int) state.popLong());
                    case F2D -> state.push((double) state.popFloat());
                    case F2I -> state.push((int) state.popFloat());
                    case D2F -> state.push((float) state.popDouble());
                    case D2I -> state.push((int) state.popDouble());
                    case NEWARRAY -> state.push(newPrimitiveArray(((IntInsnNode) insn).operand, arraySize(state)));
                    case ANEWARRAY -> {
                        if (mpc != null) {
                            stop();
                        }
                        int size = arraySize(state);
                        if (des != null) {
                            String component = ((TypeInsnNode) insn).desc;
                            state.push(switch (component) {
                                case "java/lang/String" -> new String[size];
                                case "java/lang/Integer" -> new Integer[size];
                                default -> throw new Stopped();
                            });
                        } else {
                            state.push(new Object[size]);
                        }
                    }
                    case ARRAYLENGTH -> state.push(arrayLength(state.pop()));
                    case AALOAD -> {
                        int index = state.popInt();
                        Object array = state.pop();
                        state.push(arrayGet(array, index));
                    }
                    case IALOAD, BALOAD, CALOAD, SALOAD, LALOAD, FALOAD, DALOAD -> {
                        int index = state.popInt();
                        Object array = state.pop();
                        state.push(arrayGet(array, index));
                    }
                    case AASTORE, IASTORE, BASTORE, CASTORE, SASTORE, LASTORE, FASTORE, DASTORE -> {
                        Object value = state.pop();
                        int index = state.popInt();
                        Object array = state.pop();
                        arraySet(array, index, value, opcode);
                        if (mpc != null) {
                            mpc.arrayWritten(array);
                        }
                    }
                    case GETSTATIC -> {
                        FieldInsnNode field = (FieldInsnNode) insn;
                        if (mpc != null) {
                            state.push(mpc.readField(field, null));
                            break;
                        }
                        if (des != null) {
                            if (!field.owner.equals(owner.name)) {
                                stop();
                            }
                            String key = field.name + ":" + field.desc;
                            if (!des.writes.containsKey(key) && !des.constants.containsKey(key)) {
                                stop();
                            }
                            state.push(des.writes.getOrDefault(key, des.constants.get(key)));
                            break;
                        }
                        Optional<Object> known = context.knownValues().getStatic(field.owner, field.name, field.desc);
                        if (known.isPresent()) {
                            state.push(known.get());
                        } else {
                            Object jdk = jdkStatic(field.owner, field.name, field.desc);
                            if (jdk == UNKNOWN) {
                                stop();
                            }
                            state.push(jdk);
                        }
                    }
                    case PUTSTATIC -> {
                        FieldInsnNode field = (FieldInsnNode) insn;
                        Object value = state.pop();
                        if (mpc != null) {
                            mpc.writeField(field, null, value);
                        } else if (des != null) {
                            value = normalize(value);
                            if (!field.owner.equals(owner.name) || !isKnown(value)
                                    || context.isFieldExcluded(field.owner, field.name, field.desc)) {
                                stop();
                            }
                            des.writes.put(field.name + ":" + field.desc, value);
                        } else if (state.allowStaticWrites && isKnown(value)) {
                            context.knownValues().putStatic(field.owner, field.name, field.desc, cloneArrayIfNeeded(value));
                            state.changedFields.put(field.owner + "." + field.name + ":" + field.desc, value);
                        }
                    }
                    case GETFIELD, PUTFIELD -> {
                        if (mpc == null) {
                            stop();
                        }
                        FieldInsnNode field = (FieldInsnNode) insn;
                        if (opcode == GETFIELD) {
                            state.push(mpc.readField(field, state.pop()));
                        } else {
                            Object value = state.pop();
                            mpc.writeField(field, state.pop(), value);
                        }
                    }
                    case NEW -> {
                        String type = ((TypeInsnNode) insn).desc;
                        state.push(mpc == null ? new NewObject(type) : mpc.allocate(type));
                    }
                    case CHECKCAST -> {
                        if (mpc != null) {
                            Object value = state.pop();
                            if (value != null && !mpc.isInstance(((TypeInsnNode) insn).desc, value)) {
                                stop();
                            }
                            state.push(value);
                        } else if (des != null) {
                            Object value = state.pop();
                            if (value != null && !matchesDesCast(value, ((TypeInsnNode) insn).desc)) {
                                stop();
                            }
                            state.push(value);
                        }
                    }
                    case INSTANCEOF -> {
                        if (des != null) {
                            stop();
                        }
                        Object value = state.pop();
                        state.push(mpc == null
                                ? (value != null && value != UNKNOWN ? 1 : 0)
                                : (mpc.isInstance(((TypeInsnNode) insn).desc, value) ? 1 : 0));
                    }
                    case INVOKEVIRTUAL, INVOKEINTERFACE, INVOKESPECIAL, INVOKESTATIC -> invoke(state, owner, (MethodInsnNode) insn);
                    case GOTO -> next = indexes.get(((JumpInsnNode) insn).label);
                    case IFEQ, IFNE, IFLT, IFGE, IFGT, IFLE, IFNULL, IFNONNULL -> {
                        Object value = state.pop();
                        if (!isKnown(value)) {
                            stop();
                        }
                        if (singleJump(opcode, value)) {
                            next = indexes.get(((JumpInsnNode) insn).label);
                        }
                    }
                    case IF_ICMPEQ, IF_ICMPNE, IF_ICMPLT, IF_ICMPGE, IF_ICMPGT, IF_ICMPLE -> {
                        int right = state.popInt();
                        int left = state.popInt();
                        if (intJump(opcode, left, right)) {
                            next = indexes.get(((JumpInsnNode) insn).label);
                        }
                    }
                    case IF_ACMPEQ, IF_ACMPNE -> {
                        Object right = state.pop();
                        Object left = state.pop();
                        if (des != null && (!isKnown(left) || !isKnown(right))) {
                            stop();
                        }
                        if (opcode == IF_ACMPEQ ? left == right : left != right) {
                            next = indexes.get(((JumpInsnNode) insn).label);
                        }
                    }
                    case TABLESWITCH -> {
                        int key = state.popInt();
                        TableSwitchInsnNode table = (TableSwitchInsnNode) insn;
                        LabelNode label = key >= table.min && key <= table.max ? table.labels.get(key - table.min) : table.dflt;
                        next = indexes.get(label);
                    }
                    case LOOKUPSWITCH -> {
                        int key = state.popInt();
                        LookupSwitchInsnNode lookup = (LookupSwitchInsnNode) insn;
                        LabelNode label = lookup.dflt;
                        for (int i = 0; i < lookup.keys.size(); i++) {
                            if (lookup.keys.get(i) == key) {
                                label = lookup.labels.get(i);
                                break;
                            }
                        }
                        next = indexes.get(label);
                    }
                    case IRETURN, LRETURN, FRETURN, DRETURN, ARETURN -> {
                        Object returnValue = state.pop();
                        if (des != null) {
                            returnValue = normalize(returnValue);
                        }
                        return new Result(true, isKnown(returnValue) ? returnValue : null, true, state.changedFields);
                    }
                    case RETURN -> {
                        if (des != null && !state.stack.isEmpty()) {
                            stop();
                        }
                        return new Result(true, null, true, state.changedFields);
                    }
                    default -> stop();
                }
                pc = next;
            }
        } catch (Stopped ignored) {
            return new Result(false, null, false, state.changedFields);
        } catch (RuntimeException ignored) {
            return new Result(false, null, false, state.changedFields);
        }

        return new Result(false, null, false, state.changedFields);
    }

    private int arraySize(State state) {
        int size = state.popInt();
        if (mpc != null) {
            mpc.reserve(size);
        }
        if (des != null) {
            des.allocate(size);
        }
        return size;
    }

    static final class Code {
        final AbstractInsnNode[] instructions;
        final Map<AbstractInsnNode, Integer> indexes = new IdentityHashMap<>();

        Code(MethodNode method) {
            instructions = method.instructions.toArray();
            for (int i = 0; i < instructions.length; i++) {
                indexes.put(instructions[i], i);
            }
        }
    }

    private void invoke(State state, ClassNode owner, MethodInsnNode method) {
        Type[] args = Type.getArgumentTypes(method.desc);
        Object[] values = new Object[args.length];
        for (int i = args.length - 1; i >= 0; i--) {
            values[i] = state.pop();
        }
        Object receiver = null;
        if (method.getOpcode() != INVOKESTATIC) {
            receiver = state.pop();
        }

        Object result;
        try {
            if (mpc != null) {
                result = mpc.invoke(method.getOpcode(), method.owner, method.name, method.desc, receiver, values);
            } else if (des != null) {
                result = invokeDes(state, owner, method, receiver, values);
            } else {
                result = invokeKnown(state, owner, method, receiver, values);
            }
        } catch (Exception e) {
            stop();
            return;
        }

        Type returnType = Type.getReturnType(method.desc);
        if (returnType.getSort() != Type.VOID) {
            state.push(result);
        }
    }

    private Object invokeDes(State state, ClassNode owner, MethodInsnNode method, Object receiver, Object[] args)
            throws Exception {
        receiver = normalize(receiver);
        for (int i = 0; i < args.length; i++) {
            args[i] = normalize(args[i]);
        }
        if (method.owner.equals(owner.name) && method.getOpcode() == INVOKESTATIC) {
            MethodNode decoder = des.decoders.stream().filter(target -> target.name.equals(method.name)
                    && target.desc.equals(method.desc)).findFirst().orElseThrow(Stopped::new);
            Result result = executeMethod(owner, decoder, args);
            if (!result.completed || !(result.returnValue instanceof String)) {
                stop();
            }
            return result.returnValue;
        }
        String signature = method.owner + "." + method.name + method.desc;
        return switch (signature) {
            case "javax/crypto/Cipher.getInstance(Ljava/lang/String;)Ljavax/crypto/Cipher;" -> {
                String algorithm = (String) args[0];
                if (!algorithm.equals("DES/CBC/NoPadding") && !algorithm.equals("DES/CBC/PKCS5Padding")) {
                    stop();
                }
                yield Cipher.getInstance(algorithm);
            }
            case "javax/crypto/SecretKeyFactory.getInstance(Ljava/lang/String;)Ljavax/crypto/SecretKeyFactory;" -> {
                if (!"DES".equals(args[0])) {
                    stop();
                }
                yield SecretKeyFactory.getInstance("DES");
            }
            case "javax/crypto/spec/DESKeySpec.<init>([B)V" -> {
                ((NewObject) receiver).value = new DESKeySpec((byte[]) args[0]);
                yield null;
            }
            case "javax/crypto/spec/IvParameterSpec.<init>([B)V" -> {
                ((NewObject) receiver).value = new IvParameterSpec((byte[]) args[0]);
                yield null;
            }
            case "javax/crypto/SecretKeyFactory.generateSecret(Ljava/security/spec/KeySpec;)Ljavax/crypto/SecretKey;" ->
                    ((SecretKeyFactory) receiver).generateSecret((DESKeySpec) args[0]);
            case "javax/crypto/Cipher.init(ILjava/security/Key;Ljava/security/spec/AlgorithmParameterSpec;)V" -> {
                if (!Integer.valueOf(Cipher.DECRYPT_MODE).equals(args[0])) {
                    stop();
                }
                ((Cipher) receiver).init(Cipher.DECRYPT_MODE, (javax.crypto.SecretKey) args[1], (IvParameterSpec) args[2]);
                yield null;
            }
            case "javax/crypto/Cipher.doFinal([B)[B" -> ((Cipher) receiver).doFinal((byte[]) args[0]);
            case "java/lang/String.intern()Ljava/lang/String;" -> des.intern((String) receiver);
            case "java/lang/String.getBytes(Ljava/lang/String;)[B" -> {
                if (!"ISO-8859-1".equals(args[0]) && !"UTF-8".equals(args[0])) {
                    stop();
                }
                yield invokeKnown(state, owner, method, receiver, args);
            }
            case "java/lang/String.<init>([BLjava/lang/String;)V" -> {
                if (!"ISO-8859-1".equals(args[1]) && !"UTF-8".equals(args[1])) {
                    stop();
                }
                yield invokeKnown(state, owner, method, receiver, args);
            }
            case "java/lang/String.length()I", "java/lang/String.charAt(I)C",
                 "java/lang/String.substring(I)Ljava/lang/String;",
                 "java/lang/String.substring(II)Ljava/lang/String;", "java/lang/String.toCharArray()[C",
                 "java/lang/String.<init>([C)V", "java/lang/String.<init>([CII)V",
                 "java/lang/Integer.valueOf(I)Ljava/lang/Integer;", "java/lang/Integer.intValue()I" ->
                    invokeKnown(state, owner, method, receiver, args);
            default -> unknownCall();
        };
    }

    private static boolean matchesDesCast(Object value, String type) {
        return switch (type) {
            case "java/lang/String" -> value instanceof String;
            case "java/lang/Integer" -> value instanceof Integer;
            case "[B" -> value instanceof byte[];
            case "[C" -> value instanceof char[];
            case "[I" -> value instanceof int[];
            case "[J" -> value instanceof long[];
            case "[Ljava/lang/String;" -> value instanceof String[];
            case "[Ljava/lang/Integer;" -> value instanceof Integer[];
            default -> false;
        };
    }

    private static final class DesRegion {
        final MethodNode entry;
        final Map<Integer, Number> locals;
        final Map<String, Object> constants;
        final Set<MethodNode> decoders;
        final Map<String, Object> writes = new LinkedHashMap<>();
        final Set<String> interned = java.util.Collections.newSetFromMap(new IdentityHashMap<>());
        int steps = 100_000;
        int allocations = 100_000;

        DesRegion(MethodNode entry, Map<Integer, Number> locals, Map<String, Object> constants,
                  Set<MethodNode> decoders) {
            this.entry = entry;
            this.locals = locals;
            this.constants = constants;
            this.decoders = decoders;
        }

        String intern(String string) {
            String pooled = string.intern();
            interned.add(pooled);
            return pooled;
        }

        void allocate(int elements) {
            if (elements < 0 || elements > 16_384 || (allocations -= elements) < 0) {
                stop();
            }
        }

        boolean canEmit(Object value) {
            if (value instanceof String string) {
                return string.length() <= 21_000 && interned.contains(string);
            }
            if (value instanceof String[] strings) {
                return strings.length <= 256 && Arrays.stream(strings).allMatch(this::canEmit);
            }
            return value == null || value instanceof Number
                    || value instanceof long[] longs && longs.length <= 256
                    || value instanceof int[] ints && ints.length <= 256;
        }
    }

    private Object invokeKnown(State state, ClassNode owner, MethodInsnNode method, Object receiver, Object[] args) {
        receiver = normalize(receiver);
        for (int i = 0; i < args.length; i++) {
            args[i] = normalize(args[i]);
        }

        if (method.name.equals("<init>") && receiver instanceof NewObject object && method.owner.equals("java/lang/String")) {
            object.value = switch (method.desc) {
                case "([C)V" -> new String((char[]) args[0]);
                case "([CII)V" -> new String((char[]) args[0], (Integer) args[1], (Integer) args[2]);
                case "([BLjava/lang/String;)V" -> new String((byte[]) args[0], charset((String) args[1]));
                default -> unknownCall();
            };
            return null;
        }

        if (method.owner.equals("java/lang/String")) {
            String value = (String) receiver;
            return switch (method.name + method.desc) {
                case "length()I" -> value.length();
                case "charAt(I)C" -> (int) value.charAt((Integer) args[0]);
                case "substring(I)Ljava/lang/String;" -> value.substring((Integer) args[0]);
                case "substring(II)Ljava/lang/String;" -> value.substring((Integer) args[0], (Integer) args[1]);
                case "toCharArray()[C" -> value.toCharArray();
                case "intern()Ljava/lang/String;" -> value.intern();
                case "hashCode()I" -> value.hashCode();
                case "isEmpty()Z" -> value.isEmpty() ? 1 : 0;
                case "equals(Ljava/lang/Object;)Z" -> value.equals(args[0]) ? 1 : 0;
                case "contains(Ljava/lang/CharSequence;)Z" -> value.contains((CharSequence) args[0]) ? 1 : 0;
                case "startsWith(Ljava/lang/String;)Z" -> value.startsWith((String) args[0]) ? 1 : 0;
                case "indexOf(II)I" -> value.indexOf((Integer) args[0], (Integer) args[1]);
                case "replace(CC)Ljava/lang/String;" -> value.replace((char) ((Integer) args[0]).intValue(), (char) ((Integer) args[1]).intValue());
                case "getBytes(Ljava/lang/String;)[B" -> bytes(value, (String) args[0]);
                case "getBytes(Ljava/nio/charset/Charset;)[B" -> value.getBytes((Charset) args[0]);
                default -> unknownCall();
            };
        }

        if (method.owner.equals("java/lang/StringBuilder") || method.owner.equals("java/lang/StringBuffer")) {
            if (method.name.equals("<init>")) {
                if (receiver instanceof NewObject object) {
                    object.value = new StringBuilder();
                    return null;
                }
                return null;
            }
            StringBuilder builder = asBuilder(receiver);
            if (method.name.equals("append")) {
                builder.append(args[0]);
                return receiver;
            }
            if (method.name.equals("toString") && method.desc.equals("()Ljava/lang/String;")) {
                return builder.toString();
            }
        }

        if (method.owner.equals("java/lang/String") && method.name.equals("<init>")) {
            return null;
        }

        if (method.owner.equals("java/lang/Integer") && method.name.equals("valueOf")) {
            return args[0];
        }
        if (method.owner.equals("java/lang/Integer") && method.name.equals("intValue")) {
            return receiver;
        }
        if (method.owner.equals("java/lang/Integer") && method.name.equals("reverse")) {
            return Integer.reverse(asInt(args[0]));
        }
        if (method.owner.equals("java/lang/Integer") && method.name.equals("rotateLeft")) {
            return Integer.rotateLeft(asInt(args[0]), asInt(args[1]));
        }
        if (method.owner.equals("java/lang/Integer") && method.name.equals("rotateRight")) {
            return Integer.rotateRight(asInt(args[0]), asInt(args[1]));
        }
        if (method.owner.equals("java/lang/Long") && method.name.equals("valueOf")) {
            return args[0];
        }
        if (method.owner.equals("java/lang/Long") && method.name.equals("longValue")) {
            return receiver;
        }
        if (method.owner.equals("java/lang/Long") && method.name.equals("reverse")) {
            return Long.reverse(asLong(args[0]));
        }
        if (method.owner.equals("java/lang/Long") && method.name.equals("rotateLeft")) {
            return Long.rotateLeft(asLong(args[0]), asInt(args[1]));
        }
        if (method.owner.equals("java/lang/Long") && method.name.equals("rotateRight")) {
            return Long.rotateRight(asLong(args[0]), asInt(args[1]));
        }
        if (method.owner.equals("java/lang/Float") && method.name.equals("intBitsToFloat")) {
            return Float.intBitsToFloat(asInt(args[0]));
        }
        if (method.owner.equals("java/lang/Float") && method.name.equals("floatToIntBits")) {
            return Float.floatToIntBits(((Number) args[0]).floatValue());
        }
        if (method.owner.equals("java/lang/Float") && method.name.equals("floatToRawIntBits")) {
            return Float.floatToRawIntBits(((Number) args[0]).floatValue());
        }
        if (method.owner.equals("java/lang/Double") && method.name.equals("longBitsToDouble")) {
            return Double.longBitsToDouble(asLong(args[0]));
        }
        if (method.owner.equals("java/lang/Double") && method.name.equals("doubleToLongBits")) {
            return Double.doubleToLongBits(((Number) args[0]).doubleValue());
        }
        if (method.owner.equals("java/lang/Double") && method.name.equals("doubleToRawLongBits")) {
            return Double.doubleToRawLongBits(((Number) args[0]).doubleValue());
        }
        if (method.owner.equals("java/lang/Boolean") && method.name.equals("booleanValue")) {
            return receiver instanceof Boolean bool ? (bool ? 1 : 0) : receiver;
        }
        if (method.owner.equals("java/lang/Boolean") && method.name.equals("valueOf")) {
            return args[0];
        }
        if (method.owner.equals("java/lang/Byte") && (method.name.equals("byteValue") || method.name.equals("valueOf"))) {
            return args.length == 0 ? (byte) asInt(receiver) : (byte) asInt(args[0]);
        }
        if (method.owner.equals("java/lang/Short") && (method.name.equals("shortValue") || method.name.equals("valueOf"))) {
            return args.length == 0 ? (short) asInt(receiver) : (short) asInt(args[0]);
        }
        if (method.owner.equals("java/lang/Character") && (method.name.equals("charValue") || method.name.equals("valueOf"))) {
            return args.length == 0 ? (char) asInt(receiver) : (char) asInt(args[0]);
        }
        if (method.owner.equals("java/lang/String") && method.name.equals("valueOf")) {
            return String.valueOf(args[0]);
        }
        if (method.owner.equals("java/util/Arrays") && method.name.equals("asList")) {
            if (args[0] instanceof Object[] array) {
                return Arrays.asList(array);
            }
        }

        if (method.getOpcode() == INVOKESTATIC && method.owner.equals(owner.name)) {
            Optional<MethodNode> target = context.findMethod(method.owner, method.name, method.desc);
            if (target.isPresent() && target.get().instructions.size() < 500) {
                Result result = executeMethod(owner, target.get(), args, state.allowStaticWrites);
                if (result.completed && (Type.getReturnType(method.desc).getSort() == Type.VOID || result.returnValue != null)) {
                    return result.returnValue;
                }
            }
        }

        return unknownCall();
    }

    private static byte[] bytes(String value, String charset) {
        return value.getBytes(charset(charset));
    }

    private static Charset charset(String charset) {
        if ("ISO-8859-1".equalsIgnoreCase(charset)) {
            return StandardCharsets.ISO_8859_1;
        }
        if ("UTF-8".equalsIgnoreCase(charset)) {
            return StandardCharsets.UTF_8;
        }
        return Charset.forName(charset);
    }

    private static Object jdkStatic(String owner, String name, String desc) {
        if (desc.equals("Ljava/lang/Class;") && name.equals("TYPE")) {
            return switch (owner) {
                case "java/lang/Boolean" -> boolean.class;
                case "java/lang/Byte" -> byte.class;
                case "java/lang/Character" -> char.class;
                case "java/lang/Short" -> short.class;
                case "java/lang/Integer" -> int.class;
                case "java/lang/Float" -> float.class;
                case "java/lang/Long" -> long.class;
                case "java/lang/Double" -> double.class;
                case "java/lang/Void" -> void.class;
                default -> UNKNOWN;
            };
        }
        if (owner.equals("java/nio/charset/StandardCharsets") && name.equals("UTF_8")) {
            return StandardCharsets.UTF_8;
        }
        if (owner.equals("java/nio/charset/StandardCharsets") && name.equals("ISO_8859_1")) {
            return StandardCharsets.ISO_8859_1;
        }
        return UNKNOWN;
    }

    private static StringBuilder asBuilder(Object value) {
        if (value instanceof NewObject object && object.value instanceof StringBuilder builder) {
            return builder;
        }
        if (value instanceof StringBuilder builder) {
            return builder;
        }
        stop();
        return null;
    }

    private static Object unknownCall() {
        stop();
        return null;
    }

    private static void stop() {
        throw new Stopped();
    }

    private static int intOp(int opcode, int right, int left) {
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
            default -> throw new Stopped();
        };
    }

    private static long longOp(int opcode, long right, long left) {
        return switch (opcode) {
            case LADD -> left + right;
            case LSUB -> left - right;
            case LMUL -> left * right;
            case LDIV -> left / right;
            case LREM -> left % right;
            case LAND -> left & right;
            case LOR -> left | right;
            case LXOR -> left ^ right;
            default -> throw new Stopped();
        };
    }

    private static long longShift(int opcode, long value, int shift) {
        return switch (opcode) {
            case LSHL -> value << shift;
            case LSHR -> value >> shift;
            case LUSHR -> value >>> shift;
            default -> throw new Stopped();
        };
    }

    private static boolean singleJump(int opcode, Object value) {
        if (opcode == IFNULL) {
            return value == null;
        }
        if (opcode == IFNONNULL) {
            return value != null;
        }
        int intValue = asInt(value);
        return switch (opcode) {
            case IFEQ -> intValue == 0;
            case IFNE -> intValue != 0;
            case IFLT -> intValue < 0;
            case IFGE -> intValue >= 0;
            case IFGT -> intValue > 0;
            case IFLE -> intValue <= 0;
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

    private static Object newPrimitiveArray(int operand, int size) {
        return switch (operand) {
            case T_BOOLEAN -> new boolean[size];
            case T_CHAR -> new char[size];
            case T_FLOAT -> new float[size];
            case T_DOUBLE -> new double[size];
            case T_BYTE -> new byte[size];
            case T_SHORT -> new short[size];
            case T_INT -> new int[size];
            case T_LONG -> new long[size];
            default -> throw new Stopped();
        };
    }

    private static int arrayLength(Object array) {
        if (array instanceof Object[] a) return a.length;
        if (array instanceof int[] a) return a.length;
        if (array instanceof long[] a) return a.length;
        if (array instanceof byte[] a) return a.length;
        if (array instanceof char[] a) return a.length;
        if (array instanceof short[] a) return a.length;
        if (array instanceof boolean[] a) return a.length;
        if (array instanceof float[] a) return a.length;
        if (array instanceof double[] a) return a.length;
        throw new Stopped();
    }

    private static Object arrayGet(Object array, int index) {
        if (array instanceof Object[] a) return normalize(a[index]);
        if (array instanceof int[] a) return a[index];
        if (array instanceof long[] a) return a[index];
        if (array instanceof byte[] a) return (int) a[index];
        if (array instanceof char[] a) return (int) a[index];
        if (array instanceof short[] a) return (int) a[index];
        if (array instanceof boolean[] a) return a[index] ? 1 : 0;
        if (array instanceof float[] a) return a[index];
        if (array instanceof double[] a) return a[index];
        throw new Stopped();
    }

    private static void arraySet(Object array, int index, Object value, int opcode) {
        if (array instanceof Object[] a) {
            a[index] = normalize(value);
        } else if (array instanceof int[] a) {
            a[index] = asInt(value);
        } else if (array instanceof long[] a) {
            a[index] = asLong(value);
        } else if (array instanceof byte[] a) {
            a[index] = (byte) asInt(value);
        } else if (array instanceof char[] a) {
            a[index] = (char) asInt(value);
        } else if (array instanceof short[] a) {
            a[index] = (short) asInt(value);
        } else if (array instanceof boolean[] a) {
            a[index] = asInt(value) != 0;
        } else if (array instanceof float[] a) {
            a[index] = ((Number) value).floatValue();
        } else if (array instanceof double[] a) {
            a[index] = ((Number) value).doubleValue();
        } else {
            throw new Stopped();
        }
    }

    private static Object cloneArrayIfNeeded(Object value) {
        if (value instanceof Object[] a) return a.clone();
        if (value instanceof int[] a) return a.clone();
        if (value instanceof long[] a) return a.clone();
        if (value instanceof byte[] a) return a.clone();
        if (value instanceof char[] a) return a.clone();
        if (value instanceof short[] a) return a.clone();
        if (value instanceof boolean[] a) return a.clone();
        if (value instanceof float[] a) return a.clone();
        if (value instanceof double[] a) return a.clone();
        return value;
    }

    private static boolean isKnown(Object value) {
        if (value == UNKNOWN) {
            return false;
        }
        if (value instanceof NewObject object) {
            return object.value != null;
        }
        return true;
    }

    private static Object normalize(Object value) {
        if (value instanceof NewObject object && object.value != null) {
            return object.value;
        }
        return value;
    }

    private static int asInt(Object value) {
        value = normalize(value);
        if (value instanceof Integer i) return i;
        if (value instanceof Boolean b) return b ? 1 : 0;
        if (value instanceof Character c) return c;
        if (value instanceof Number n) return n.intValue();
        throw new Stopped();
    }

    private static long asLong(Object value) {
        value = normalize(value);
        if (value instanceof Long l) return l;
        if (value instanceof Number n) return n.longValue();
        throw new Stopped();
    }

    private static int slotSize(Object value) {
        value = normalize(value);
        return value instanceof Long || value instanceof Double ? 2 : 1;
    }

    private static final class State {
        final ClassNode owner;
        final MethodNode method;
        final Object[] locals;
        final ArrayList<Object> stack = new ArrayList<>();
        final boolean allowStaticWrites;
        final Map<String, Object> changedFields = new HashMap<>();

        State(ClassNode owner, MethodNode method, boolean allowStaticWrites) {
            this.owner = owner;
            this.method = method;
            this.allowStaticWrites = allowStaticWrites;
            this.locals = new Object[Math.max(method.maxLocals + 16, 64)];
            Arrays.fill(this.locals, UNKNOWN);
        }

        void push(Object value) {
            stack.add(normalize(value));
        }

        Object pop() {
            if (stack.isEmpty()) {
                throw new Stopped();
            }
            return stack.remove(stack.size() - 1);
        }

        int popInt() {
            return asInt(pop());
        }

        long popLong() {
            return asLong(pop());
        }

        float popFloat() {
            Object value = normalize(pop());
            if (value instanceof Number n) return n.floatValue();
            throw new Stopped();
        }

        double popDouble() {
            Object value = normalize(pop());
            if (value instanceof Number n) return n.doubleValue();
            throw new Stopped();
        }

        void popSlots(int slots) {
            int remaining = slots;
            while (remaining > 0) {
                Object value = pop();
                remaining -= slotSize(value);
            }
            if (remaining != 0) {
                throw new Stopped();
            }
        }

        void dup() {
            Object v1 = pop();
            if (slotSize(v1) != 1) throw new Stopped();
            push(v1);
            push(v1);
        }

        void dupX1() {
            Object v1 = pop();
            Object v2 = pop();
            if (slotSize(v1) != 1 || slotSize(v2) != 1) throw new Stopped();
            push(v1);
            push(v2);
            push(v1);
        }

        void dupX2() {
            Object v1 = pop();
            Object v2 = pop();
            if (slotSize(v1) != 1) throw new Stopped();
            if (slotSize(v2) == 2) {
                push(v1);
                push(v2);
                push(v1);
            } else {
                Object v3 = pop();
                if (slotSize(v3) != 1) throw new Stopped();
                push(v1);
                push(v3);
                push(v2);
                push(v1);
            }
        }

        void dup2() {
            Object v1 = pop();
            if (slotSize(v1) == 2) {
                push(v1);
                push(v1);
            } else {
                Object v2 = pop();
                if (slotSize(v2) != 1) throw new Stopped();
                push(v2);
                push(v1);
                push(v2);
                push(v1);
            }
        }

        void dup2X1() {
            Object v1 = pop();
            if (slotSize(v1) == 2) {
                Object v2 = pop();
                if (slotSize(v2) != 1) throw new Stopped();
                push(v1);
                push(v2);
                push(v1);
            } else {
                Object v2 = pop();
                Object v3 = pop();
                if (slotSize(v1) != 1 || slotSize(v2) != 1 || slotSize(v3) != 1) throw new Stopped();
                push(v2);
                push(v1);
                push(v3);
                push(v2);
                push(v1);
            }
        }

        void dup2X2() {
            Object v1 = pop();
            if (slotSize(v1) == 2) {
                Object v2 = pop();
                if (slotSize(v2) == 2) {
                    push(v1);
                    push(v2);
                    push(v1);
                } else {
                    Object v3 = pop();
                    if (slotSize(v3) != 1) throw new Stopped();
                    push(v1);
                    push(v3);
                    push(v2);
                    push(v1);
                }
            } else {
                Object v2 = pop();
                if (slotSize(v2) != 1) throw new Stopped();
                Object v3 = pop();
                if (slotSize(v3) == 2) {
                    push(v2);
                    push(v1);
                    push(v3);
                    push(v2);
                    push(v1);
                } else {
                    Object v4 = pop();
                    if (slotSize(v4) != 1) throw new Stopped();
                    push(v2);
                    push(v1);
                    push(v4);
                    push(v3);
                    push(v2);
                    push(v1);
                }
            }
        }

        void swap() {
            Object v1 = pop();
            Object v2 = pop();
            if (slotSize(v1) != 1 || slotSize(v2) != 1) throw new Stopped();
            push(v1);
            push(v2);
        }
    }

    private static final class NewObject {
        final String type;
        Object value;

        NewObject(String type) {
            this.type = type;
        }
    }

    private static final class Stopped extends RuntimeException {
    }

    public static final class Result {
        public final boolean completed;
        public final Object returnValue;
        public final boolean returned;
        public final Map<String, Object> changedFields;

        Result(boolean completed, Object returnValue, boolean returned, Map<String, Object> changedFields) {
            this.completed = completed;
            this.returnValue = returnValue;
            this.returned = returned;
            this.changedFields = changedFields;
        }

        static Result empty(boolean completed) {
            return new Result(completed, null, false, Map.of());
        }
    }
}
