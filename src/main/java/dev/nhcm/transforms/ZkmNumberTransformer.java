package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.eval.ConstantInterpreter;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ValueResolver;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;
import org.objectweb.asm.tree.analysis.Analyzer;
import org.objectweb.asm.tree.analysis.AnalyzerException;
import org.objectweb.asm.tree.analysis.Frame;
import org.objectweb.asm.tree.analysis.SourceInterpreter;
import org.objectweb.asm.tree.analysis.SourceValue;

import java.util.Collections;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

public final class ZkmNumberTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-numbers";
    }

    @Override
    public int transform(TransformContext context) {
        if (!context.options().decryptNumbers) {
            return 0;
        }

        int changes = interpretStaticInitializers(context);
        Map<String, CachedNumberMethod> cachedMethods = detectCachedNumberMethods(context);
        Map<String, SimpleCachedNumberMethod> simpleMethods = detectSimpleCachedNumberMethods(context);
        simpleMethods.keySet().removeAll(cachedMethods.keySet());
        ConstantInterpreter interpreter = new ConstantInterpreter(context, 30_000);
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof MethodInsnNode call) || call.getOpcode() != INVOKESTATIC) {
                        continue;
                    }
                    if (context.isMethodExcluded(call.owner, call.name, call.desc)) {
                        continue;
                    }
                    Type returnType = Type.getReturnType(call.desc);
                    if (!isPrimitiveOrBoxable(returnType)) {
                        continue;
                    }
                    Type[] args = Type.getArgumentTypes(call.desc);
                    CachedNumberMethod cached = cachedMethods.get(methodKey(call.owner, call.name, call.desc));
                    SimpleCachedNumberMethod simple = simpleMethods.get(methodKey(call.owner, call.name, call.desc));
                    ArgumentConstants constants = collectArgumentConstants(
                            context, jarClass.node().name, method, call, args, cached != null || simple != null);
                    if (constants == null) {
                        continue;
                    }

                    Object value = null;
                    if (cached != null && constants.values.length == 2
                            && constants.values[0] instanceof Number first
                            && constants.values[1] instanceof Number key) {
                        value = cached.decrypt(context, first.intValue(), key.longValue());
                    }
                    if (value == null && simple != null && constants.values.length == 2
                            && constants.values[0] instanceof Number first
                            && constants.values[1] instanceof Number key) {
                        value = simple.decrypt(context, first.intValue(), key.longValue());
                    }
                    if (value != null && canInline(value)) {
                        replaceCall(method, call, constants, value);
                        changes++;
                        continue;
                    }

                    Optional<MethodNode> target = context.findMethod(call.owner, call.name, call.desc);
                    if (target.isEmpty() || target.get().instructions.size() > 900) {
                        continue;
                    }

                    ConstantInterpreter.Result result = interpreter.executeMethod(
                            context.findClass(call.owner).orElse(jarClass.node()),
                            target.get(),
                            constants.values);
                    if (!result.completed || result.returnValue == null || !canInline(result.returnValue)) {
                        continue;
                    }

                    replaceCall(method, call, constants, result.returnValue);
                    changes++;
                }
            }
        }
        if (context.options().debug && changes > 0 && !cachedMethods.isEmpty()) {
            context.log().debug("zkm-numbers detected cached helpers: " + cachedMethods.size());
        }
        return changes;
    }

    private static Map<String, SimpleCachedNumberMethod> detectSimpleCachedNumberMethods(TransformContext context) {
        Map<String, SimpleCachedNumberMethod> result = new HashMap<>();
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                SimpleCachedNumberMethod detected = detectSimpleCachedNumberMethod(method);
                if (detected != null) {
                    result.put(methodKey(jarClass.node().name, method), detected);
                }
            }
        }
        return result;
    }

    private static SimpleCachedNumberMethod detectSimpleCachedNumberMethod(MethodNode method) {
        Type[] args = Type.getArgumentTypes(method.desc);
        Type returnType = Type.getReturnType(method.desc);
        if ((method.access & ACC_STATIC) == 0
                || args.length != 2
                || args[0].getSort() != Type.INT
                || args[1].getSort() != Type.LONG
                || !isPrimitiveOrBoxable(returnType)) {
            return null;
        }

        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        FieldInsnNode pool = null;
        int poolIndex = -1;
        for (int i = 0; i + 2 < insns.size(); i++) {
            if (insns.get(i) instanceof FieldInsnNode field
                    && field.getOpcode() == GETSTATIC
                    && field.desc.equals("[J")
                    && insns.get(i + 2).getOpcode() == LALOAD) {
                pool = field;
                poolIndex = i;
                break;
            }
        }
        if (pool == null) {
            return null;
        }

        int indexXor = 0;
        int xorConstants = 0;
        boolean sawFirstArgument = false;
        for (int i = 0; i < poolIndex; i++) {
            AbstractInsnNode insn = insns.get(i);
            if (insn instanceof VarInsnNode load && load.getOpcode() == ILOAD && load.var == 0) {
                sawFirstArgument = true;
            }
            if (insn.getOpcode() == IXOR) {
                Optional<Integer> constant = AsmHelper.intValue(i > 0 ? insns.get(i - 1) : null);
                if (constant.isPresent()) {
                    indexXor ^= constant.get();
                    xorConstants++;
                }
            }
        }
        if (!sawFirstArgument || xorConstants == 0) {
            return null;
        }

        Long fixedKey = null;
        boolean usesCallKey = false;
        for (int i = poolIndex + 3; i < insns.size() && i <= poolIndex + 10; i++) {
            if (insns.get(i) instanceof VarInsnNode load && load.getOpcode() == LLOAD && load.var == 1) {
                usesCallKey = true;
            }
            Optional<Long> constant = AsmHelper.longValue(insns.get(i));
            if (constant.isPresent()) {
                fixedKey = constant.get();
            }
            if (insns.get(i).getOpcode() == LXOR) {
                break;
            }
        }
        if (!usesCallKey && fixedKey == null) {
            return null;
        }
        return new SimpleCachedNumberMethod(pool.owner, pool.name, pool.desc,
                indexXor, usesCallKey, fixedKey == null ? 0L : fixedKey, returnType);
    }

    private static int interpretStaticInitializers(TransformContext context) {
        int before = context.knownValues().staticFields().size();
        ConstantInterpreter interpreter = new ConstantInterpreter(context);
        for (JarClass jarClass : context.classes()) {
            if (!context.isClassExcluded(jarClass)) {
                interpreter.executeStaticInitializer(jarClass.node());
            }
        }
        return Math.max(0, context.knownValues().staticFields().size() - before);
    }

    private static Map<String, CachedNumberMethod> detectCachedNumberMethods(TransformContext context) {
        Map<String, CachedNumberMethod> result = new HashMap<>();
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            ClassNode owner = jarClass.node();
            for (MethodNode method : owner.methods) {
                if (context.isMethodExcluded(owner, method)) {
                    continue;
                }
                CachedNumberMethod cached = detectCachedNumberMethod(owner, method);
                if (cached != null) {
                    result.put(methodKey(owner.name, method), cached);
                }
            }
        }
        return result;
    }

    private static CachedNumberMethod detectCachedNumberMethod(ClassNode owner, MethodNode method) {
        Type returnType = Type.getReturnType(method.desc);
        Type[] args = Type.getArgumentTypes(method.desc);
        if ((method.access & ACC_STATIC) == 0
                || args.length != 2
                || args[0].getSort() != Type.INT
                || args[1].getSort() != Type.LONG
                || !isPrimitiveOrBoxable(returnType)) {
            return null;
        }

        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        Integer seed = null;
        for (int i = 0; i + 1 < insns.size(); i++) {
            if (insns.get(i).getOpcode() != IXOR || !(insns.get(i + 1) instanceof VarInsnNode store) || store.getOpcode() != ISTORE) {
                continue;
            }
            Optional<Integer> value = AsmHelper.intValue(i > 0 ? insns.get(i - 1) : null);
            if (value.isPresent() && hasIndexMaskPrefix(insns, i)) {
                seed = value.get();
                break;
            }
        }
        if (seed == null) {
            return null;
        }

        FieldInsnNode pool = null;
        for (int i = 0; i + 2 < insns.size(); i++) {
            if (insns.get(i) instanceof FieldInsnNode field
                    && field.getOpcode() == GETSTATIC
                    && field.desc.equals("[J")
                    && insns.get(i + 2).getOpcode() == LALOAD) {
                pool = field;
                break;
            }
        }
        if (pool == null) {
            return null;
        }

        NumberMode mode = NumberMode.NORMAL;
        for (AbstractInsnNode insn : insns) {
            if (insn instanceof MethodInsnNode call) {
                if (call.owner.equals("java/lang/Float") && call.name.equals("intBitsToFloat") && call.desc.equals("(I)F")) {
                    mode = NumberMode.FLOAT_BITS;
                } else if (call.owner.equals("java/lang/Double") && call.name.equals("longBitsToDouble") && call.desc.equals("(J)D")) {
                    mode = NumberMode.DOUBLE_BITS;
                }
            }
        }
        return new CachedNumberMethod(pool.owner, pool.name, pool.desc, seed, returnType, mode);
    }

    private static boolean hasIndexMaskPrefix(List<AbstractInsnNode> insns, int ixorIndex) {
        int start = Math.max(0, ixorIndex - 8);
        boolean iload0 = false;
        boolean lload1 = false;
        boolean mask = false;
        boolean land = false;
        boolean l2i = false;
        boolean firstXor = false;
        for (int i = start; i < ixorIndex; i++) {
            AbstractInsnNode insn = insns.get(i);
            if (insn instanceof VarInsnNode var) {
                if (var.getOpcode() == ILOAD && var.var == 0) {
                    iload0 = true;
                } else if (var.getOpcode() == LLOAD && var.var == 1) {
                    lload1 = true;
                }
            }
            if (AsmHelper.longValue(insn).filter(value -> value == 32767L).isPresent()) {
                mask = true;
            }
            if (insn.getOpcode() == LAND) {
                land = true;
            } else if (insn.getOpcode() == L2I) {
                l2i = true;
            } else if (insn.getOpcode() == IXOR) {
                firstXor = true;
            }
        }
        return iload0 && lload1 && mask && land && l2i && firstXor;
    }

    private static void replaceCall(MethodNode method, MethodInsnNode call, ArgumentConstants constants, Object value) {
        if (!constants.separatedProducers.isEmpty()) {
            method.instructions.insertBefore(call, AsmHelper.pushConstant(value));
            for (AbstractInsnNode producer : constants.separatedProducers) {
                method.instructions.remove(producer);
            }
            method.instructions.remove(call);
            return;
        }
        AbstractInsnNode first = constants.firstInsn == null ? call : constants.firstInsn;
        InsnList replacement = new InsnList();
        replacement.add(AsmHelper.pushConstant(value));
        method.instructions.insertBefore(first, replacement);
        AsmHelper.removeInclusive(method.instructions, first, call);
    }

    private static ArgumentConstants collectArgumentConstants(TransformContext context,
                                                              String owner,
                                                              MethodNode method,
                                                              MethodInsnNode call,
                                                              Type[] args,
                                                              boolean allowSeparatedConstants) {
        ValueResolver.Arguments arguments = ValueResolver.collectArguments(context, method, call, args);
        if (arguments != null) {
            return new ArgumentConstants(arguments.firstInsn(), arguments.values(), List.of());
        }
        return allowSeparatedConstants ? collectSeparatedConstantArguments(owner, method, call, args) : null;
    }

    private static ArgumentConstants collectSeparatedConstantArguments(String owner,
                                                                       MethodNode method,
                                                                       MethodInsnNode call,
                                                                       Type[] args) {
        if (args.length == 0) {
            return null;
        }
        AbstractInsnNode[] instructions = method.instructions.toArray();
        int callIndex = -1;
        for (int i = 0; i < instructions.length; i++) {
            if (instructions[i] == call) {
                callIndex = i;
                break;
            }
        }
        if (callIndex < 0) {
            return null;
        }
        try {
            Frame<SourceValue>[] frames = new Analyzer<>(new SourceInterpreter()).analyze(owner, method);
            Frame<SourceValue> frame = frames[callIndex];
            if (frame == null || frame.getStackSize() < args.length) {
                return null;
            }
            Object[] values = new Object[args.length];
            AbstractInsnNode[] producers = new AbstractInsnNode[args.length];
            Set<AbstractInsnNode> unique = Collections.newSetFromMap(new IdentityHashMap<>());
            int stackIndex = frame.getStackSize();
            for (int i = args.length - 1; i >= 0; i--) {
                SourceValue source = frame.getStack(--stackIndex);
                if (source == null || source.insns.size() != 1) {
                    return null;
                }
                AbstractInsnNode producer = source.insns.iterator().next();
                Optional<Object> constant = directConstant(producer, args[i]);
                if (constant.isEmpty() || !unique.add(producer)) {
                    return null;
                }
                values[i] = constant.get();
                producers[i] = producer;
            }
            return new ArgumentConstants(null, values, List.of(producers));
        } catch (AnalyzerException | RuntimeException ignored) {
            return null;
        }
    }

    private static Optional<Object> directConstant(AbstractInsnNode instruction, Type type) {
        return switch (type.getSort()) {
            case Type.BOOLEAN, Type.BYTE, Type.CHAR, Type.SHORT, Type.INT ->
                    AsmHelper.intValue(instruction).map(value -> (Object) value);
            case Type.LONG -> AsmHelper.longValue(instruction).map(value -> (Object) value);
            case Type.FLOAT -> AsmHelper.floatValue(instruction).map(value -> (Object) value);
            case Type.DOUBLE -> AsmHelper.doubleValue(instruction).map(value -> (Object) value);
            default -> Optional.empty();
        };
    }

    private static boolean isPrimitiveOrBoxable(Type type) {
        return switch (type.getSort()) {
            case Type.BOOLEAN, Type.BYTE, Type.CHAR, Type.SHORT, Type.INT, Type.LONG, Type.FLOAT, Type.DOUBLE -> true;
            default -> false;
        };
    }

    private static boolean canInline(Object value) {
        return value instanceof Integer
                || value instanceof Long
                || value instanceof Float
                || value instanceof Double
                || value instanceof Boolean
                || value instanceof Byte
                || value instanceof Short
                || value instanceof Character;
    }

    private static String methodKey(String owner, MethodNode method) {
        return methodKey(owner, method.name, method.desc);
    }

    private static String methodKey(String owner, String name, String desc) {
        return owner + "." + name + desc;
    }

    private static final class ArgumentConstants {
        final AbstractInsnNode firstInsn;
        final Object[] values;
        final List<AbstractInsnNode> separatedProducers;

        ArgumentConstants(AbstractInsnNode firstInsn,
                          Object[] values,
                          List<AbstractInsnNode> separatedProducers) {
            this.firstInsn = firstInsn;
            this.values = values;
            this.separatedProducers = separatedProducers;
        }
    }

    private enum NumberMode {
        NORMAL,
        FLOAT_BITS,
        DOUBLE_BITS
    }

    private record CachedNumberMethod(String arrayOwner,
                                      String arrayName,
                                      String arrayDesc,
                                      int indexXor,
                                      Type returnType,
                                      NumberMode mode) {
        Object decrypt(TransformContext context, int first, long key) {
            Optional<Object> known = context.knownValues().getStatic(arrayOwner, arrayName, arrayDesc);
            if (known.isEmpty() || !(known.get() instanceof long[] pool)) {
                return null;
            }
            int index = first ^ (int) (key & 32767L) ^ indexXor;
            if (index < 0 || index >= pool.length) {
                return null;
            }
            long raw = pool[index] ^ key;
            return switch (returnType.getSort()) {
                case Type.BOOLEAN -> ((int) raw) != 0 ? 1 : 0;
                case Type.BYTE -> (int) (byte) raw;
                case Type.CHAR -> (int) (char) raw;
                case Type.SHORT -> (int) (short) raw;
                case Type.INT -> (int) raw;
                case Type.LONG -> raw;
                case Type.FLOAT -> mode == NumberMode.FLOAT_BITS
                        ? Float.intBitsToFloat((int) raw)
                        : (float) raw;
                case Type.DOUBLE -> mode == NumberMode.DOUBLE_BITS
                        ? Double.longBitsToDouble(raw)
                        : (double) raw;
                default -> null;
            };
        }
    }

    private record SimpleCachedNumberMethod(String arrayOwner,
                                            String arrayName,
                                            String arrayDesc,
                                            int indexXor,
                                            boolean usesCallKey,
                                            long fixedKey,
                                            Type returnType) {
        Object decrypt(TransformContext context, int first, long callKey) {
            Optional<Object> known = context.knownValues().getStatic(arrayOwner, arrayName, arrayDesc);
            if (known.isEmpty() || !(known.get() instanceof long[] pool)) {
                return null;
            }
            int index = first ^ indexXor;
            if (index < 0 || index >= pool.length) {
                return null;
            }
            long raw = pool[index] ^ (usesCallKey ? callKey : fixedKey);
            return switch (returnType.getSort()) {
                case Type.BOOLEAN -> ((int) raw) != 0 ? 1 : 0;
                case Type.BYTE -> (int) (byte) raw;
                case Type.CHAR -> (int) (char) raw;
                case Type.SHORT -> (int) (short) raw;
                case Type.INT -> (int) raw;
                case Type.LONG -> raw;
                case Type.FLOAT -> Float.intBitsToFloat((int) raw);
                case Type.DOUBLE -> Double.longBitsToDouble(raw);
                default -> null;
            };
        }
    }
}
