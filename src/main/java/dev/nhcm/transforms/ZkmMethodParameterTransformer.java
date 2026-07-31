package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.IincInsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;

public final class ZkmMethodParameterTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-method-params";
    }

    @Override
    public int transform(TransformContext context) {
        Map<MethodKey, MethodOwner> methods = collectMethods(context);
        Map<String, List<ClassNode>> interfaceImplementers = collectInterfaceImplementers(context);
        Map<MethodKey, Observations> observations = new HashMap<>();
        int observedCallsites = 0;

        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof MethodInsnNode call)) {
                        continue;
                    }
                    Type[] args = Type.getArgumentTypes(call.desc);
                    if (!hasPrimitiveArgument(args)) {
                        continue;
                    }

                    List<MethodKey> targets = targetsForCall(context, methods, interfaceImplementers, call);
                    if (targets.isEmpty()) {
                        continue;
                    }

                    CallArguments values = collectCallArguments(context, method, call, args);
                    if (values == null) {
                        values = CallArguments.unknown(args);
                    }
                    observedCallsites++;
                    for (MethodKey target : targets) {
                        observations.computeIfAbsent(target, ignored -> new Observations(args)).observe(values);
                    }
                }
            }
        }

        int changes = 0;
        int changedMethods = 0;
        for (Map.Entry<MethodKey, Observations> entry : observations.entrySet()) {
            MethodOwner owner = methods.get(entry.getKey());
            if (owner == null || owner.method.name.equals("<clinit>") || owner.method.instructions.size() == 0) {
                continue;
            }
            Map<Integer, Object> constants = entry.getValue().stableConstants();
            if (constants.isEmpty()) {
                continue;
            }
            Map<Integer, Object> zkmConstants = filterZkmParameterConstants(owner.method, constants);
            if (zkmConstants.isEmpty()) {
                continue;
            }
            int methodChanges = inlineParameterLoads(owner.method, zkmConstants);
            if (methodChanges > 0) {
                changes += methodChanges;
                changedMethods++;
            }
        }

        if (context.options().verbose && changedMethods > 0) {
            context.note("ZKM method parameter constants: inlined " + changes + " loads across "
                    + changedMethods + " methods from " + observedCallsites + " observed callsites.");
        }
        return changes;
    }

    private static Map<MethodKey, MethodOwner> collectMethods(TransformContext context) {
        Map<MethodKey, MethodOwner> result = new LinkedHashMap<>();
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            ClassNode owner = jarClass.node();
            for (MethodNode method : owner.methods) {
                if (context.isMethodExcluded(owner, method)) {
                    continue;
                }
                result.put(new MethodKey(owner.name, method.name, method.desc), new MethodOwner(owner, method));
            }
        }
        return result;
    }

    private static Map<String, List<ClassNode>> collectInterfaceImplementers(TransformContext context) {
        Map<String, List<ClassNode>> result = new HashMap<>();
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            ClassNode node = jarClass.node();
            if ((node.access & ACC_INTERFACE) != 0) {
                continue;
            }
            for (JarClass possibleInterface : context.classes()) {
                if (context.isClassExcluded(possibleInterface)) {
                    continue;
                }
                ClassNode iface = possibleInterface.node();
                if ((iface.access & ACC_INTERFACE) != 0 && implementsInterface(context, node, iface.name)) {
                    result.computeIfAbsent(iface.name, ignored -> new ArrayList<>()).add(node);
                }
            }
        }
        return result;
    }

    private static boolean implementsInterface(TransformContext context, ClassNode node, String interfaceName) {
        if (node.interfaces != null) {
            for (String direct : node.interfaces) {
                if (direct.equals(interfaceName)) {
                    return true;
                }
                Optional<ClassNode> directNode = context.findClass(direct);
                if (directNode.isPresent() && implementsInterface(context, directNode.get(), interfaceName)) {
                    return true;
                }
            }
        }
        if (node.superName != null) {
            Optional<ClassNode> parent = context.findClass(node.superName);
            return parent.isPresent() && implementsInterface(context, parent.get(), interfaceName);
        }
        return false;
    }

    private static List<MethodKey> targetsForCall(TransformContext context,
                                                  Map<MethodKey, MethodOwner> methods,
                                                  Map<String, List<ClassNode>> interfaceImplementers,
                                                  MethodInsnNode call) {
        List<MethodKey> result = new ArrayList<>();
        MethodKey direct = new MethodKey(call.owner, call.name, call.desc);
        Optional<ClassNode> owner = context.findClass(call.owner);
        boolean ownerIsInterface = owner.isPresent() && (owner.get().access & ACC_INTERFACE) != 0;

        if (ownerIsInterface || call.getOpcode() == INVOKEINTERFACE) {
            List<ClassNode> implementers = interfaceImplementers.getOrDefault(call.owner, List.of());
            for (ClassNode implementer : implementers) {
                MethodKey candidate = new MethodKey(implementer.name, call.name, call.desc);
                MethodOwner method = methods.get(candidate);
                if (method != null && (method.method.access & ACC_ABSTRACT) == 0) {
                    result.add(candidate);
                }
            }
            return result;
        }

        if (methods.containsKey(direct)) {
            result.add(direct);
        }
        return result;
    }

    private static CallArguments collectCallArguments(TransformContext context,
                                                      MethodNode method,
                                                      MethodInsnNode call,
                                                      Type[] args) {
        Object[] values = new Object[args.length];
        boolean[] known = new boolean[args.length];
        AbstractInsnNode cursor = AsmHelper.previousReal(call);

        for (int i = args.length - 1; i >= 0; i--) {
            Producer producer = readProducer(context, method, cursor, args[i], 0);
            if (producer == null) {
                return CallArguments.partialUnknown(args, values, known, i);
            }
            if (isPrimitive(args[i]) && producer.known()) {
                values[i] = normalize(producer.value(), args[i]);
                known[i] = values[i] != null;
            }
            cursor = AsmHelper.previousReal(producer.firstInsn());
        }
        return new CallArguments(values, known);
    }

    private static Producer readProducer(TransformContext context,
                                         MethodNode method,
                                         AbstractInsnNode last,
                                         Type type,
                                         int depth) {
        if (last == null || depth > 8) {
            return null;
        }
        if (type.getSort() == Type.OBJECT || type.getSort() == Type.ARRAY) {
            return readObjectProducer(context, method, last, depth + 1);
        }

        int opcode = last.getOpcode();
        if ((opcode == DUP && type.getSize() == 1) || (opcode == DUP2 && type.getSize() == 2)) {
            Producer source = readProducer(context, method, AsmHelper.previousReal(last), type, depth + 1);
            if (source == null) {
                return null;
            }
            return new Producer(last, last, normalize(source.value(), type), source.known());
        }

        Optional<?> direct = directPrimitiveConstant(last, type);
        if (direct.isPresent()) {
            return new Producer(last, last, normalize(direct.get(), type), true);
        }

        if (last instanceof VarInsnNode var && isLoadForType(var.getOpcode(), type)) {
            Producer local = findKnownLocalProducer(context, method, var, type, depth + 1);
            if (local != null && local.known()) {
                return new Producer(var, var, local.value(), true);
            }
            return new Producer(var, var, null, false);
        }

        if (isBinaryForType(opcode, type)) {
            Type rightType = rightTypeForBinary(opcode, type);
            Producer right = readProducer(context, method, AsmHelper.previousReal(last), rightType, depth + 1);
            if (right == null) {
                return null;
            }
            Producer left = readProducer(context, method, AsmHelper.previousReal(right.firstInsn()), leftTypeForBinary(opcode, type), depth + 1);
            if (left == null) {
                return null;
            }
            Object value = foldBinary(opcode, left.value(), right.value());
            return new Producer(left.firstInsn(), last, value, value != null);
        }

        if (isPrimitiveConversion(opcode)) {
            Type input = conversionInputType(opcode);
            Type output = conversionOutputType(opcode);
            if (output.getSort() == type.getSort() || isIntLike(output) && isIntLike(type)) {
                Producer producer = readProducer(context, method, AsmHelper.previousReal(last), input, depth + 1);
                if (producer == null) {
                    return null;
                }
                Object value = convert(opcode, producer.value());
                return new Producer(producer.firstInsn(), last, normalize(value, type), value != null);
            }
        }

        if (last instanceof FieldInsnNode field && (field.getOpcode() == GETSTATIC || field.getOpcode() == GETFIELD)) {
            AbstractInsnNode first = last;
            if (field.getOpcode() == GETFIELD) {
                Producer owner = readObjectProducer(context, method, AsmHelper.previousReal(field), depth + 1);
                if (owner == null) {
                    return null;
                }
                first = owner.firstInsn();
            }
            if (field.getOpcode() == GETSTATIC) {
                Optional<Object> known = context.knownValues().getStatic(field.owner, field.name, field.desc);
                if (known.isPresent()) {
                    Object value = normalize(known.get(), type);
                    return new Producer(first, last, value, value != null);
                }
            }
            return new Producer(first, last, null, false);
        }

        if (last instanceof MethodInsnNode call) {
            Type ret = Type.getReturnType(call.desc);
            if (ret.getSort() == type.getSort() || isIntLike(ret) && isIntLike(type)) {
                Producer skipped = skipMethodInvocation(context, method, call, depth + 1);
                if (skipped != null) {
                    return new Producer(skipped.firstInsn(), last, null, false);
                }
            }
        }

        if (last instanceof InvokeDynamicInsnNode indy) {
            Type ret = Type.getReturnType(indy.desc);
            if (ret.getSort() == type.getSort() || isIntLike(ret) && isIntLike(type)) {
                Producer skipped = skipInvokeDynamic(context, method, indy, depth + 1);
                if (skipped != null) {
                    return new Producer(skipped.firstInsn(), last, null, false);
                }
            }
        }

        return null;
    }

    private static Producer readObjectProducer(TransformContext context,
                                               MethodNode method,
                                               AbstractInsnNode last,
                                               int depth) {
        if (last == null || depth > 8) {
            return null;
        }
        int opcode = last.getOpcode();
        if (opcode == DUP) {
            Producer source = readObjectProducer(context, method, AsmHelper.previousReal(last), depth + 1);
            return source == null ? null : new Producer(last, last, null, false);
        }
        if (opcode == ACONST_NULL || last instanceof org.objectweb.asm.tree.LdcInsnNode || last instanceof VarInsnNode && opcode == ALOAD) {
            return new Producer(last, last, null, false);
        }
        if (last instanceof TypeInsnNode typeInsn && typeInsn.getOpcode() == CHECKCAST) {
            Producer producer = readObjectProducer(context, method, AsmHelper.previousReal(typeInsn), depth + 1);
            return producer == null ? null : new Producer(producer.firstInsn(), last, null, false);
        }
        if (last instanceof TypeInsnNode typeInsn && typeInsn.getOpcode() == NEW) {
            return new Producer(typeInsn, typeInsn, null, false);
        }
        if (last instanceof FieldInsnNode field) {
            if (field.getOpcode() == GETSTATIC) {
                return new Producer(field, field, null, false);
            }
            if (field.getOpcode() == GETFIELD) {
                Producer owner = readObjectProducer(context, method, AsmHelper.previousReal(field), depth + 1);
                return owner == null ? null : new Producer(owner.firstInsn(), field, null, false);
            }
        }
        if (last instanceof MethodInsnNode call && Type.getReturnType(call.desc).getSort() != Type.VOID) {
            Producer skipped = skipMethodInvocation(context, method, call, depth + 1);
            return skipped == null ? null : new Producer(skipped.firstInsn(), call, null, false);
        }
        if (last instanceof InvokeDynamicInsnNode indy && Type.getReturnType(indy.desc).getSort() != Type.VOID) {
            Producer skipped = skipInvokeDynamic(context, method, indy, depth + 1);
            return skipped == null ? null : new Producer(skipped.firstInsn(), indy, null, false);
        }
        if (opcode >= IALOAD && opcode <= SALOAD) {
            Producer index = readProducer(context, method, AsmHelper.previousReal(last), Type.INT_TYPE, depth + 1);
            if (index == null) {
                return null;
            }
            Producer array = readObjectProducer(context, method, AsmHelper.previousReal(index.firstInsn()), depth + 1);
            return array == null ? null : new Producer(array.firstInsn(), last, null, false);
        }
        return null;
    }

    private static Producer skipMethodInvocation(TransformContext context,
                                                 MethodNode method,
                                                 MethodInsnNode call,
                                                 int depth) {
        Type[] args = Type.getArgumentTypes(call.desc);
        AbstractInsnNode cursor = AsmHelper.previousReal(call);
        AbstractInsnNode first = call;
        for (int i = args.length - 1; i >= 0; i--) {
            Producer producer = readProducer(context, method, cursor, args[i], depth + 1);
            if (producer == null) {
                return null;
            }
            first = producer.firstInsn();
            cursor = AsmHelper.previousReal(producer.firstInsn());
        }
        if (call.getOpcode() != INVOKESTATIC) {
            Producer receiver = readObjectProducer(context, method, cursor, depth + 1);
            if (receiver == null) {
                return null;
            }
            first = receiver.firstInsn();
        }
        return new Producer(first, call, null, false);
    }

    private static Producer skipInvokeDynamic(TransformContext context,
                                              MethodNode method,
                                              InvokeDynamicInsnNode indy,
                                              int depth) {
        Type[] args = Type.getArgumentTypes(indy.desc);
        AbstractInsnNode cursor = AsmHelper.previousReal(indy);
        AbstractInsnNode first = indy;
        for (int i = args.length - 1; i >= 0; i--) {
            Producer producer = readProducer(context, method, cursor, args[i], depth + 1);
            if (producer == null) {
                return null;
            }
            first = producer.firstInsn();
            cursor = AsmHelper.previousReal(producer.firstInsn());
        }
        return new Producer(first, indy, null, false);
    }

    private static Producer findKnownLocalProducer(TransformContext context,
                                                   MethodNode method,
                                                   VarInsnNode load,
                                                   Type type,
                                                   int depth) {
        for (AbstractInsnNode cursor = AsmHelper.previousReal(load); cursor != null; cursor = AsmHelper.previousReal(cursor)) {
            if (cursor instanceof VarInsnNode store && store.var == load.var) {
                if (isStoreForType(store.getOpcode(), type)) {
                    return readProducer(context, method, AsmHelper.previousReal(store), type, depth + 1);
                }
                if (store.getOpcode() != load.getOpcode()) {
                    return null;
                }
            }
            if (cursor instanceof IincInsnNode iinc && iinc.var == load.var) {
                return null;
            }
            if (cursor instanceof org.objectweb.asm.tree.LabelNode || cursor instanceof org.objectweb.asm.tree.JumpInsnNode) {
                break;
            }
        }
        return null;
    }

    private static Map<Integer, Object> filterZkmParameterConstants(MethodNode method, Map<Integer, Object> constants) {
        Type[] args = Type.getArgumentTypes(method.desc);
        int[] slots = parameterSlots(method.access, args);
        Map<Integer, Object> result = new LinkedHashMap<>();
        for (Integer argIndex : constants.keySet()) {
            if (argIndex >= args.length || !isPrimitive(args[argIndex])) {
                continue;
            }
            if ((method.access & ACC_PRIVATE) == 0
                    && !isDedicatedZkmKeyUse(method, args[argIndex], slots[argIndex])) {
                continue;
            }
            if (looksLikeZkmKeyUse(method, args[argIndex], slots[argIndex])) {
                result.put(argIndex, constants.get(argIndex));
            }
        }
        return result;
    }

    private static boolean isDedicatedZkmKeyUse(MethodNode method, Type type, int slot) {
        boolean sawLoad = false;
        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        for (int index = 0; index < insns.size(); index++) {
            AbstractInsnNode insn = insns.get(index);
            if (writesSlot(insn, slot, type.getSize())) {
                return false;
            }
            if (!(insn instanceof VarInsnNode load)
                    || load.var != slot
                    || !isLoadForType(load.getOpcode(), type)) {
                continue;
            }
            sawLoad = true;
            boolean reachesZkmDecryptor = false;
            for (int next = index + 1; next < insns.size() && next <= index + 14; next++) {
                AbstractInsnNode candidate = insns.get(next);
                if (candidate instanceof InvokeDynamicInsnNode indy
                        && hasLongKeyArgument(Type.getArgumentTypes(indy.desc))) {
                    reachesZkmDecryptor = true;
                    break;
                }
                if (candidate instanceof MethodInsnNode call
                        && isIntLongDecryptor(call.desc)) {
                    reachesZkmDecryptor = true;
                    break;
                }
            }
            if (!reachesZkmDecryptor) {
                return false;
            }
        }
        return sawLoad;
    }

    private static boolean hasLongKeyArgument(Type[] args) {
        return args.length > 0 && args[args.length - 1].getSort() == Type.LONG;
    }

    private static boolean isIntLongDecryptor(String desc) {
        Type[] args = Type.getArgumentTypes(desc);
        return args.length == 2
                && args[0].getSort() == Type.INT
                && args[1].getSort() == Type.LONG;
    }

    private static boolean looksLikeZkmKeyUse(MethodNode method, Type type, int slot) {
        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        int limit = Math.min(insns.size(), 260);
        for (int i = 0; i < limit; i++) {
            AbstractInsnNode insn = insns.get(i);
            if (writesSlot(insn, slot, type.getSize())) {
                return false;
            }
            if (insn instanceof VarInsnNode load && load.var == slot && isLoadForType(load.getOpcode(), type)) {
                if (hasKeyOperationNearby(insns, i, type)) {
                    return true;
                }
            }
        }
        return false;
    }

    private static boolean hasKeyOperationNearby(List<AbstractInsnNode> insns, int index, Type type) {
        int limit = Math.min(insns.size(), index + 14);
        for (int i = index + 1; i < limit; i++) {
            AbstractInsnNode insn = insns.get(i);
            int opcode = insn.getOpcode();
            if (isKeyArithmetic(opcode, type)) {
                return true;
            }
            if (insn instanceof InvokeDynamicInsnNode indy && type.getSort() == Type.LONG) {
                Type[] args = Type.getArgumentTypes(indy.desc);
                if (args.length >= 2 && args[args.length - 1].getSort() == Type.LONG && args[args.length - 2].getSort() == Type.LONG) {
                    return true;
                }
            }
            if (insn instanceof MethodInsnNode call && call.getOpcode() == INVOKESTATIC) {
                Type[] args = Type.getArgumentTypes(call.desc);
                Type ret = Type.getReturnType(call.desc);
                if ((ret.getSort() == Type.OBJECT || isPrimitive(ret)) && hasPrimitiveArgument(args)) {
                    return true;
                }
            }
        }
        return false;
    }

    private static boolean isKeyArithmetic(int opcode, Type type) {
        return switch (type.getSort()) {
            case Type.LONG -> opcode == LXOR || opcode == LAND || opcode == LOR || opcode == LADD || opcode == LSUB
                    || opcode == LMUL || opcode == LCMP || opcode == L2I || opcode == LSHL || opcode == LSHR || opcode == LUSHR;
            case Type.FLOAT -> opcode == FADD || opcode == FSUB || opcode == FMUL || opcode == FDIV || opcode == FREM || opcode == FCMPL || opcode == FCMPG;
            case Type.DOUBLE -> opcode == DADD || opcode == DSUB || opcode == DMUL || opcode == DDIV || opcode == DREM || opcode == DCMPL || opcode == DCMPG;
            default -> opcode == IXOR || opcode == IAND || opcode == IOR || opcode == IADD || opcode == ISUB || opcode == IMUL
                    || opcode == ISHL || opcode == ISHR || opcode == IUSHR || opcode == I2L || opcode == I2B || opcode == I2C || opcode == I2S;
        };
    }

    private static int inlineParameterLoads(MethodNode method, Map<Integer, Object> constants) {
        Type[] args = Type.getArgumentTypes(method.desc);
        int[] slots = parameterSlots(method.access, args);
        Map<Integer, ParamConstant> bySlot = new HashMap<>();
        for (Map.Entry<Integer, Object> entry : constants.entrySet()) {
            int arg = entry.getKey();
            bySlot.put(slots[arg], new ParamConstant(args[arg], entry.getValue()));
        }

        int changes = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof VarInsnNode var) {
                ParamConstant constant = bySlot.get(var.var);
                if (constant != null && isLoadForType(var.getOpcode(), constant.type())) {
                    method.instructions.set(var, AsmHelper.pushConstant(constant.value()));
                    changes++;
                    continue;
                }
                closeWrittenSlots(bySlot, var);
            } else if (insn instanceof IincInsnNode iinc) {
                bySlot.remove(iinc.var);
            }
            if (bySlot.isEmpty()) {
                break;
            }
        }
        return changes;
    }

    private static void closeWrittenSlots(Map<Integer, ParamConstant> bySlot, VarInsnNode var) {
        int size = storeSize(var.getOpcode());
        if (size == 0) {
            return;
        }
        bySlot.entrySet().removeIf(entry -> overlaps(entry.getKey(), entry.getValue().type().getSize(), var.var, size));
    }

    private static boolean writesSlot(AbstractInsnNode insn, int slot, int size) {
        if (insn instanceof VarInsnNode var) {
            int storeSize = storeSize(var.getOpcode());
            return storeSize != 0 && overlaps(slot, size, var.var, storeSize);
        }
        return insn instanceof IincInsnNode iinc && overlaps(slot, size, iinc.var, 1);
    }

    private static boolean overlaps(int firstSlot, int firstSize, int secondSlot, int secondSize) {
        return firstSlot < secondSlot + secondSize && secondSlot < firstSlot + firstSize;
    }

    private static int storeSize(int opcode) {
        return switch (opcode) {
            case ISTORE, FSTORE, ASTORE -> 1;
            case LSTORE, DSTORE -> 2;
            default -> 0;
        };
    }

    private static int[] parameterSlots(int access, Type[] args) {
        int[] slots = new int[args.length];
        int slot = (access & ACC_STATIC) == 0 ? 1 : 0;
        for (int i = 0; i < args.length; i++) {
            slots[i] = slot;
            slot += args[i].getSize();
        }
        return slots;
    }

    private static Optional<?> directPrimitiveConstant(AbstractInsnNode insn, Type type) {
        return switch (type.getSort()) {
            case Type.BOOLEAN, Type.BYTE, Type.CHAR, Type.SHORT, Type.INT -> AsmHelper.intValue(insn);
            case Type.LONG -> AsmHelper.longValue(insn);
            case Type.FLOAT -> AsmHelper.floatValue(insn);
            case Type.DOUBLE -> AsmHelper.doubleValue(insn);
            default -> Optional.empty();
        };
    }

    private static Object normalize(Object value, Type type) {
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
            default -> null;
        };
    }

    private static boolean hasPrimitiveArgument(Type[] args) {
        for (Type arg : args) {
            if (isPrimitive(arg)) {
                return true;
            }
        }
        return false;
    }

    private static boolean isPrimitive(Type type) {
        return switch (type.getSort()) {
            case Type.BOOLEAN, Type.BYTE, Type.CHAR, Type.SHORT, Type.INT, Type.LONG, Type.FLOAT, Type.DOUBLE -> true;
            default -> false;
        };
    }

    private static boolean isIntLike(Type type) {
        return switch (type.getSort()) {
            case Type.BOOLEAN, Type.BYTE, Type.CHAR, Type.SHORT, Type.INT -> true;
            default -> false;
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

    private record MethodKey(String owner, String name, String desc) {
    }

    private record MethodOwner(ClassNode owner, MethodNode method) {
    }

    private record Producer(AbstractInsnNode firstInsn, AbstractInsnNode lastInsn, Object value, boolean known) {
    }

    private record ParamConstant(Type type, Object value) {
    }

    private record CallArguments(Object[] values, boolean[] known) {
        static CallArguments unknown(Type[] args) {
            return partialUnknown(args, new Object[args.length], new boolean[args.length], args.length - 1);
        }

        static CallArguments partialUnknown(Type[] args, Object[] values, boolean[] known, int firstUnknown) {
            for (int i = firstUnknown; i >= 0; i--) {
                if (isPrimitive(args[i])) {
                    known[i] = false;
                    values[i] = null;
                }
            }
            return new CallArguments(values, known);
        }
    }

    private static final class Observations {
        private final Type[] args;
        private final Object[] values;
        private final boolean[] seen;
        private final boolean[] unknown;
        private final boolean[] conflict;

        Observations(Type[] args) {
            this.args = args;
            this.values = new Object[args.length];
            this.seen = new boolean[args.length];
            this.unknown = new boolean[args.length];
            this.conflict = new boolean[args.length];
        }

        void observe(CallArguments arguments) {
            for (int i = 0; i < args.length; i++) {
                if (!isPrimitive(args[i])) {
                    continue;
                }
                if (!arguments.known()[i]) {
                    unknown[i] = true;
                    continue;
                }
                Object normalized = normalize(arguments.values()[i], args[i]);
                if (normalized == null) {
                    unknown[i] = true;
                    continue;
                }
                if (!seen[i]) {
                    seen[i] = true;
                    values[i] = normalized;
                } else if (!values[i].equals(normalized)) {
                    conflict[i] = true;
                }
            }
        }

        Map<Integer, Object> stableConstants() {
            Map<Integer, Object> result = new LinkedHashMap<>();
            for (int i = 0; i < args.length; i++) {
                if (isPrimitive(args[i]) && seen[i] && !unknown[i] && !conflict[i]) {
                    result.put(i, values[i]);
                }
            }
            return result;
        }
    }
}
