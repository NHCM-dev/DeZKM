package dev.nhcm.transforms;

import dev.nhcm.analysis.PackedKeyAnalysis;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ValueResolver;
import dev.nhcm.util.ZkmAlgorithms;
import org.objectweb.asm.Handle;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.analysis.BasicValue;
import org.objectweb.asm.tree.analysis.Frame;

import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;

/**
 * Restores ZKM enhanced string and primitive constants whose bootstrap delegates
 * to a per-class DES decrypter.
 */
public final class ZkmEnhancedIndyTransformer implements Transformer, Opcodes {
    private static final String BOOTSTRAP_DESC =
            "(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/String;Ljava/lang/invoke/MethodType;)"
                    + "Ljava/lang/invoke/CallSite;";

    @Override
    public String name() {
        return "zkm-enhanced-indy";
    }

    @Override
    public int transform(TransformContext context) {
        Map<BootstrapKey, Optional<Decryptor>> cache = new HashMap<>();
        Map<MethodKey, Optional<Decryptor>> directCache = new HashMap<>();
        Map<MethodNode, Map<Integer, Number>> packedArguments = null;
        Counters counters = new Counters();

        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                Map<AbstractInsnNode, Frame<BasicValue>> frames = null;
                Map<AbstractInsnNode, Frame<BasicValue>> packedFrames = null;
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof InvokeDynamicInsnNode indy)
                            || !isEnhancedDescriptor(indy.desc)
                            || !isEnabled(context, indy.desc)
                            || indy.bsm.getTag() != H_INVOKESTATIC
                            || indy.bsmArgs.length != 0
                            || !indy.bsm.getDesc().equals(BOOTSTRAP_DESC)) {
                        continue;
                    }
                    counters.sites++;
                    BootstrapKey key = new BootstrapKey(indy.bsm.getOwner(), indy.bsm.getName(), indy.bsm.getDesc());
                    Optional<Decryptor> resolved = cache.computeIfAbsent(key, ignored -> resolveDecryptor(context, indy.bsm));
                    if (resolved.isEmpty()) {
                        counters.noDecryptor++;
                        continue;
                    }
                    Decryptor decryptor = resolved.get();
                    if (!Type.getReturnType(indy.desc).equals(decryptor.returnType)) {
                        counters.noDecryptor++;
                        continue;
                    }
                    if (frames == null) {
                        frames = ValueResolver.analyzeNumericStack(context, jarClass.node().name, method);
                    }
                    Arguments arguments = resolveArguments(frames.get(indy));
                    boolean fromPackedArguments = false;
                    if (arguments == null) {
                        if (packedArguments == null) {
                            packedArguments = PackedKeyAnalysis.analyze(context);
                        }
                        Map<Integer, Number> seeds = packedArguments.get(method);
                        if (seeds != null) {
                            if (packedFrames == null) {
                                packedFrames = ValueResolver.analyzeNumericStackOnProvenPaths(
                                        context, jarClass.node().name, method, seeds);
                            }
                            arguments = resolveArguments(packedFrames.get(indy));
                            fromPackedArguments = arguments != null;
                        }
                    }
                    if (arguments == null) {
                        counters.dynamicArguments++;
                        continue;
                    }
                    int index = arguments.encodedIndex
                            ^ (int) (arguments.key & decryptor.indexMask)
                            ^ decryptor.indexSalt;
                    Optional<Object> pool = context.knownValues().getStatic(
                            decryptor.pool.owner, decryptor.pool.name, decryptor.pool.desc);
                    if (pool.isEmpty()) {
                        counters.missingPools++;
                        counters.example("missing-pool " + jarClass.node().name + "." + method.name + method.desc
                                + " pool=" + decryptor.pool.owner + "." + decryptor.pool.name);
                        continue;
                    }
                    try {
                        Object value = decrypt(decryptor, pool.get(), index, arguments.key);
                        if (value == null) {
                            counters.invalidIndexes++;
                            counters.example("invalid-index " + jarClass.node().name + "." + method.name + method.desc
                                    + " index=" + index + " poolLength=" + poolLength(pool.get())
                                    + " encoded=" + arguments.encodedIndex + " key=" + arguments.key
                                    + " mask=" + decryptor.indexMask + " salt=" + decryptor.indexSalt);
                            continue;
                        }
                        replaceCall(method, indy, value);
                        counters.replaced++;
                        if (fromPackedArguments) {
                            counters.packedReplaced++;
                        }
                        if (decryptor.returnType.getSort() == Type.OBJECT) {
                            counters.stringReplaced++;
                        } else {
                            counters.primitiveReplaced++;
                        }
                    } catch (Exception ignored) {
                        counters.decryptFailures++;
                        counters.example("decrypt-failure " + jarClass.node().name + "." + method.name + method.desc
                                + " index=" + index + " key=" + arguments.key
                                + " type=" + decryptor.returnType.getDescriptor());
                    }
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof MethodInsnNode call)
                            || call.getOpcode() != INVOKESTATIC
                            || !isEnhancedDescriptor(call.desc)
                            || !isEnabled(context, call.desc)) {
                        continue;
                    }
                    MethodKey key = new MethodKey(call.owner, call.name, call.desc);
                    Optional<Decryptor> resolved = directCache.computeIfAbsent(
                            key, ignored -> resolveDirectDecryptor(context, call));
                    if (resolved.isEmpty()) {
                        continue;
                    }
                    counters.directSites++;
                    Decryptor decryptor = resolved.get();
                    if (frames == null) {
                        frames = ValueResolver.analyzeNumericStack(context, jarClass.node().name, method);
                    }
                    Arguments arguments = resolveArguments(frames.get(call));
                    if (arguments == null) {
                        counters.directDynamicArguments++;
                        continue;
                    }
                    int index = arguments.encodedIndex
                            ^ (int) (arguments.key & decryptor.indexMask)
                            ^ decryptor.indexSalt;
                    Optional<Object> pool = context.knownValues().getStatic(
                            decryptor.pool.owner, decryptor.pool.name, decryptor.pool.desc);
                    if (pool.isEmpty()) {
                        counters.directMissingPools++;
                        counters.example("direct-missing-pool " + jarClass.node().name + "." + method.name
                                + method.desc + " pool=" + decryptor.pool.owner + "." + decryptor.pool.name);
                        continue;
                    }
                    try {
                        Object value = decrypt(decryptor, pool.get(), index, arguments.key);
                        if (value == null) {
                            counters.directInvalidIndexes++;
                            counters.example("direct-invalid-index " + jarClass.node().name + "." + method.name
                                    + method.desc + " index=" + index + " poolLength=" + poolLength(pool.get())
                                    + " encoded=" + arguments.encodedIndex + " key=" + arguments.key);
                            continue;
                        }
                        replaceCall(method, call, value);
                        counters.directReplaced++;
                        if (decryptor.returnType.getSort() == Type.OBJECT) {
                            counters.directStringReplaced++;
                        } else {
                            counters.directPrimitiveReplaced++;
                        }
                    } catch (Exception ignored) {
                        counters.directDecryptFailures++;
                        counters.example("direct-decrypt-failure " + jarClass.node().name + "." + method.name
                                + method.desc + " index=" + index + " key=" + arguments.key
                                + " type=" + decryptor.returnType.getDescriptor());
                    }
                }
            }
        }

        if (context.options().verbose && (counters.sites > 0 || counters.directSites > 0)) {
            context.note("ZKM enhanced constants: indy " + counters.replaced + "/" + counters.sites
                    + " sites (strings=" + counters.stringReplaced
                    + ", primitives=" + counters.primitiveReplaced
                    + ", split-MPC-key=" + counters.packedReplaced
                    + ", dynamic-key=" + counters.dynamicArguments
                    + ", no-decrypter=" + counters.noDecryptor
                    + ", missing-pool=" + counters.missingPools
                    + ", invalid-index=" + counters.invalidIndexes
                    + ", decrypt-failure=" + counters.decryptFailures + "); direct "
                    + counters.directReplaced + "/" + counters.directSites
                    + " sites (strings=" + counters.directStringReplaced
                    + ", primitives=" + counters.directPrimitiveReplaced
                    + ", dynamic-key=" + counters.directDynamicArguments
                    + ", missing-pool=" + counters.directMissingPools
                    + ", invalid-index=" + counters.directInvalidIndexes
                    + ", decrypt-failure=" + counters.directDecryptFailures + ").");
            if (context.options().debug && !counters.examples.isEmpty()) {
                context.log().debug("ZKM enhanced constant examples: " + String.join(" | ", counters.examples));
            }
        }
        return counters.replaced + counters.directReplaced;
    }

    private static Optional<Decryptor> resolveDecryptor(TransformContext context, Handle bootstrapHandle) {
        Optional<ClassNode> ownerOptional = context.findClass(bootstrapHandle.getOwner());
        if (ownerOptional.isEmpty()) {
            return Optional.empty();
        }
        ClassNode owner = ownerOptional.get();
        MethodNode bootstrap = findMethod(owner, bootstrapHandle.getName(), bootstrapHandle.getDesc());
        if (bootstrap == null || context.isMethodExcluded(owner, bootstrap)) {
            return Optional.empty();
        }

        Handle adapterHandle = null;
        for (AbstractInsnNode insn : bootstrap.instructions.toArray()) {
            if (insn instanceof LdcInsnNode ldc
                    && ldc.cst instanceof Handle handle
                    && handle.getTag() == H_INVOKESTATIC
                    && handle.getOwner().equals(owner.name)
                    && handle.getDesc().contains("Ljava/lang/invoke/MutableCallSite;")
                    && handle.getDesc().endsWith("[Ljava/lang/Object;)" + Type.getReturnType(handle.getDesc()).getDescriptor())) {
                adapterHandle = handle;
                break;
            }
        }
        if (adapterHandle == null) {
            return Optional.empty();
        }

        MethodNode adapter = findMethod(owner, adapterHandle.getName(), adapterHandle.getDesc());
        if (adapter == null || context.isMethodExcluded(owner, adapter)) {
            return Optional.empty();
        }
        MethodNode decryptMethod = null;
        for (AbstractInsnNode insn : adapter.instructions.toArray()) {
            if (!(insn instanceof MethodInsnNode call)
                    || call.getOpcode() != INVOKESTATIC
                    || !call.owner.equals(owner.name)) {
                continue;
            }
            Type[] args = Type.getArgumentTypes(call.desc);
            Type result = Type.getReturnType(call.desc);
            if (args.length == 2
                    && args[0].getSort() == Type.INT
                    && args[1].getSort() == Type.LONG
                    && isSupportedReturn(result)) {
                MethodNode candidate = findMethod(owner, call.name, call.desc);
                if (candidate != null && !context.isMethodExcluded(owner, candidate)
                        && containsDesMode(candidate, result.getSort() == Type.OBJECT
                        ? "DES/CBC/PKCS5Padding"
                        : "DES/CBC/NoPadding")) {
                    decryptMethod = candidate;
                    break;
                }
            }
        }
        if (decryptMethod == null) {
            return Optional.empty();
        }

        Type returnType = Type.getReturnType(decryptMethod.desc);
        IndexFormula formula = readIndexFormula(decryptMethod);
        PoolField pool = findPoolField(owner.name, decryptMethod, returnType);
        if (formula == null || pool == null || context.isFieldExcluded(pool.owner, pool.name, pool.desc)) {
            return Optional.empty();
        }
        context.markZkmArtifactMethod(owner.name, decryptMethod);
        if (isGeneratedLinker(adapter)) {
            context.markGeneratedDesOwner(owner.name);
            context.markGeneratedHelper(owner.name, bootstrap);
            context.markGeneratedHelper(owner.name, adapter);
            context.markGeneratedHelper(owner.name, decryptMethod);
        }
        return Optional.of(new Decryptor(returnType, pool, formula.mask, formula.salt));
    }

    private static boolean isGeneratedLinker(MethodNode adapter) {
        for (AbstractInsnNode insn : adapter.instructions) {
            if (insn instanceof MethodInsnNode call && call.getOpcode() == INVOKEVIRTUAL
                    && call.owner.equals("java/lang/invoke/MutableCallSite")
                    && call.name.equals("setTarget") && call.desc.equals("(Ljava/lang/invoke/MethodHandle;)V")) {
                return true;
            }
        }
        return false;
    }

    private static Optional<Decryptor> resolveDirectDecryptor(TransformContext context, MethodInsnNode call) {
        Optional<ClassNode> ownerOptional = context.findClass(call.owner);
        if (ownerOptional.isEmpty()) {
            return Optional.empty();
        }
        MethodNode decryptMethod = findMethod(ownerOptional.get(), call.name, call.desc);
        if (decryptMethod == null || (decryptMethod.access & ACC_STATIC) == 0
                || context.isMethodExcluded(ownerOptional.get(), decryptMethod)) {
            return Optional.empty();
        }
        Type returnType = Type.getReturnType(decryptMethod.desc);
        String mode = returnType.getSort() == Type.OBJECT
                ? "DES/CBC/PKCS5Padding"
                : "DES/CBC/NoPadding";
        if (!containsDesMode(decryptMethod, mode)) {
            return Optional.empty();
        }
        IndexFormula formula = readIndexFormula(decryptMethod);
        PoolField pool = findPoolField(call.owner, decryptMethod, returnType);
        if (formula == null || pool == null || context.isFieldExcluded(pool.owner, pool.name, pool.desc)) {
            return Optional.empty();
        }
        context.markZkmArtifactMethod(call.owner, decryptMethod);
        return Optional.of(new Decryptor(returnType, pool, formula.mask, formula.salt));
    }

    private static IndexFormula readIndexFormula(MethodNode method) {
        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        long mask = -1L;
        int firstXor = -1;
        int salt = 0;
        int limit = Math.min(insns.size(), 32);
        for (int i = 0; i < limit; i++) {
            int opcode = insns.get(i).getOpcode();
            if (opcode == LAND && i > 0) {
                Optional<Long> value = AsmHelper.longValue(insns.get(i - 1));
                if (value.isPresent()) {
                    mask = value.get();
                }
            } else if (opcode == IXOR) {
                if (firstXor < 0) {
                    firstXor = i;
                } else {
                    Optional<Integer> value = AsmHelper.intValue(insns.get(i - 1));
                    if (value.isPresent()) {
                        salt = value.get();
                        return new IndexFormula(mask, salt);
                    }
                }
            }
        }
        return firstXor >= 0 ? new IndexFormula(mask, salt) : null;
    }

    private static PoolField findPoolField(String owner, MethodNode method, Type returnType) {
        String descriptor = returnType.getSort() == Type.OBJECT ? "[Ljava/lang/String;" : "[J";
        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        for (int i = 0; i < insns.size(); i++) {
            if (!(insns.get(i) instanceof FieldInsnNode field)
                    || field.getOpcode() != GETSTATIC
                    || !field.owner.equals(owner)
                    || !field.desc.equals(descriptor)) {
                continue;
            }
            int expectedLoad = returnType.getSort() == Type.OBJECT ? AALOAD : LALOAD;
            for (int j = i + 1; j < insns.size() && j <= i + 12; j++) {
                if (insns.get(j).getOpcode() == expectedLoad) {
                    if (returnType.getSort() != Type.OBJECT || hasIsoStringReadAfter(insns, j)) {
                        return new PoolField(field.owner, field.name, field.desc);
                    }
                }
            }
        }
        return null;
    }

    private static boolean hasIsoStringReadAfter(List<AbstractInsnNode> insns, int arrayLoad) {
        for (int i = arrayLoad + 1; i < insns.size() && i <= arrayLoad + 8; i++) {
            if (insns.get(i) instanceof LdcInsnNode ldc && "ISO-8859-1".equals(ldc.cst)) {
                return true;
            }
        }
        return false;
    }

    private static boolean isEnabled(TransformContext context, String descriptor) {
        return Type.getReturnType(descriptor).getSort() == Type.OBJECT
                ? context.options().decryptStrings : context.options().decryptNumbers;
    }

    private static Arguments resolveArguments(Frame<BasicValue> frame) {
        Number index = ValueResolver.numericStackValue(frame, 1);
        Number key = ValueResolver.numericStackValue(frame, 0);
        if (index instanceof Integer && key instanceof Long) {
            return new Arguments(index.intValue(), key.longValue());
        }
        return null;
    }

    private static Object decrypt(Decryptor decryptor, Object pool, int index, long key) throws Exception {
        if (decryptor.returnType.getSort() == Type.OBJECT) {
            if (!(pool instanceof String[] strings) || index < 0 || index >= strings.length || strings[index] == null) {
                return null;
            }
            return ZkmAlgorithms.decryptDesString(strings[index], key, "DES/CBC/PKCS5Padding");
        }
        if (!(pool instanceof long[] longs) || index < 0 || index >= longs.length) {
            return null;
        }
        byte[] bytes = ZkmAlgorithms.decryptDesBytes(
                ZkmAlgorithms.longToBytes(longs[index]), key, "DES/CBC/NoPadding");
        long longValue = ZkmAlgorithms.bytesToLong(bytes, 0);
        int intValue = (int) longValue;
        return switch (decryptor.returnType.getSort()) {
            case Type.BOOLEAN -> intValue == 0 ? 0 : 1;
            case Type.BYTE -> (int) (byte) intValue;
            case Type.CHAR -> (int) (char) intValue;
            case Type.SHORT -> (int) (short) intValue;
            case Type.INT -> intValue;
            case Type.FLOAT -> Float.intBitsToFloat(intValue);
            case Type.LONG -> longValue;
            case Type.DOUBLE -> Double.longBitsToDouble(longValue);
            default -> null;
        };
    }

    private static int poolLength(Object pool) {
        if (pool instanceof String[] strings) {
            return strings.length;
        }
        if (pool instanceof long[] longs) {
            return longs.length;
        }
        return -1;
    }

    private static void replaceCall(MethodNode method, AbstractInsnNode call, Object value) {
        InsnList replacement = new InsnList();
        replacement.add(new InsnNode(POP2));
        replacement.add(new InsnNode(POP));
        replacement.add(AsmHelper.pushConstant(value));
        method.instructions.insertBefore(call, replacement);
        method.instructions.remove(call);
    }

    private static boolean containsDesMode(MethodNode method, String mode) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof LdcInsnNode ldc && mode.equals(ldc.cst)) {
                return true;
            }
        }
        return false;
    }

    private static boolean isEnhancedDescriptor(String desc) {
        Type[] args = Type.getArgumentTypes(desc);
        return args.length == 2
                && args[0].getSort() == Type.INT
                && args[1].getSort() == Type.LONG
                && isSupportedReturn(Type.getReturnType(desc));
    }

    private static boolean isSupportedReturn(Type type) {
        if (type.getSort() == Type.OBJECT) {
            return type.getInternalName().equals("java/lang/String");
        }
        return switch (type.getSort()) {
            case Type.BOOLEAN, Type.BYTE, Type.CHAR, Type.SHORT, Type.INT,
                    Type.FLOAT, Type.LONG, Type.DOUBLE -> true;
            default -> false;
        };
    }

    private static MethodNode findMethod(ClassNode owner, String name, String desc) {
        for (MethodNode method : owner.methods) {
            if (method.name.equals(name) && method.desc.equals(desc)) {
                return method;
            }
        }
        return null;
    }

    private record BootstrapKey(String owner, String name, String desc) {
    }

    private record MethodKey(String owner, String name, String desc) {
    }

    private record PoolField(String owner, String name, String desc) {
    }

    private record IndexFormula(long mask, int salt) {
    }

    private record Decryptor(Type returnType, PoolField pool, long indexMask, int indexSalt) {
    }

    private record Arguments(int encodedIndex, long key) {
    }

    private static final class Counters {
        int sites;
        int replaced;
        int stringReplaced;
        int primitiveReplaced;
        int packedReplaced;
        int dynamicArguments;
        int noDecryptor;
        int missingPools;
        int invalidIndexes;
        int decryptFailures;
        int directSites;
        int directReplaced;
        int directStringReplaced;
        int directPrimitiveReplaced;
        int directDynamicArguments;
        int directMissingPools;
        int directInvalidIndexes;
        int directDecryptFailures;
        final List<String> examples = new java.util.ArrayList<>();
        final Map<String, Integer> exampleCounts = new HashMap<>();

        void example(String value) {
            int separator = value.indexOf(' ');
            String category = separator < 0 ? value : value.substring(0, separator);
            int categoryCount = exampleCounts.getOrDefault(category, 0);
            if (examples.size() < 24 && categoryCount < 3) {
                examples.add(value);
                exampleCounts.put(category, categoryCount + 1);
            }
        }
    }
}
