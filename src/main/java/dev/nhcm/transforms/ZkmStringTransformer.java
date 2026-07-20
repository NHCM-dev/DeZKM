package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.eval.ConstantInterpreter;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ValueResolver;
import dev.nhcm.util.ZkmAlgorithms;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.*;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;

public final class ZkmStringTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-strings";
    }

    @Override
    public int transform(TransformContext context) {
        int interpreted = interpretStaticInitializers(context);
        int inlinePools = extractInlineXorPools(context);
        int desPools = extractDesPools(context);
        int inlineLongPools = extractInlineLongPools(context);
        int localLongPools = replaceInlineLocalLongPools(context);
        int localStores = replaceLocalPoolFieldStores(context);
        int arrayLoadsFirst = replaceKnownArrayLoads(context);
        int invocations = replaceConstantStringInvocations(context);
        int arrayLoadsSecond = replaceKnownArrayLoads(context);
        int changes = interpreted + inlinePools + desPools + inlineLongPools + localLongPools + localStores + arrayLoadsFirst + invocations + arrayLoadsSecond;
        if (context.options().debug && changes > 0) {
            context.log().debug("zkm-strings breakdown: static=" + interpreted
                    + ", xorPools=" + inlinePools
                    + ", desPools=" + desPools
                    + ", inlineLongPools=" + inlineLongPools
                    + ", localLongPools=" + localLongPools
                    + ", localStores=" + localStores
                    + ", arrayLoads=" + (arrayLoadsFirst + arrayLoadsSecond)
                    + ", calls=" + invocations);
        }
        return changes;
    }

    private int extractInlineLongPools(TransformContext context) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            MethodNode clinit = findClinit(jarClass);
            if (clinit == null || context.isMethodExcluded(jarClass.node(), clinit)) {
                continue;
            }

            List<AbstractInsnNode> insns = AsmHelper.realInstructions(clinit);
            for (int i = 1; i + 1 < insns.size(); i++) {
                if (!(insns.get(i) instanceof IntInsnNode newArray)
                        || newArray.getOpcode() != NEWARRAY
                        || newArray.operand != T_LONG
                        || !(insns.get(i + 1) instanceof VarInsnNode store)
                        || store.getOpcode() != ASTORE) {
                    continue;
                }
                Optional<Integer> sizeValue = AsmHelper.intValue(insns.get(i - 1));
                if (sizeValue.isEmpty() || sizeValue.get() <= 0) {
                    continue;
                }
                int size = sizeValue.get();
                FieldInsnNode put = findPutstaticOfLocalAfter(insns, i, store.var, "[J", 2_400);
                if (put == null || context.isFieldExcluded(put.owner, put.name, put.desc)) {
                    continue;
                }
                int end = insns.indexOf(put);
                if (hasMethodBetween(insns, i, end, "javax/crypto/Cipher", "doFinal", "([B)[B")) {
                    continue;
                }
                Long xorKey = findPreviousStoredLongConstant(insns, i);
                if (xorKey == null) {
                    xorKey = 0L;
                }
                String encrypted = collectInlineLongPoolSegments(insns, i + 2, end, size);
                if (encrypted.length() < size * 8) {
                    continue;
                }
                try {
                    long[] values = new long[size];
                    for (int index = 0; index < size; index++) {
                        byte[] bytes = ZkmAlgorithms.isoBytes(encrypted.substring(index * 8, index * 8 + 8));
                        values[index] = ZkmAlgorithms.bytesToLong(bytes, 0) ^ xorKey;
                    }
                    if (putStaticIfAbsent(context, put, values)) {
                        changes++;
                    }
                } catch (Throwable ignored) {
                }
            }
        }
        return changes;
    }

    private int replaceInlineLocalLongPools(TransformContext context) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            MethodNode clinit = findClinit(jarClass);
            if (clinit == null || context.isMethodExcluded(jarClass.node(), clinit)) {
                continue;
            }
            List<AbstractInsnNode> insns = AsmHelper.realInstructions(clinit);
            for (int i = 1; i + 1 < insns.size(); i++) {
                if (!(insns.get(i) instanceof IntInsnNode newArray)
                        || newArray.getOpcode() != NEWARRAY
                        || newArray.operand != T_LONG
                        || !(insns.get(i + 1) instanceof VarInsnNode store)
                        || store.getOpcode() != ASTORE) {
                    continue;
                }
                Optional<Integer> sizeValue = AsmHelper.intValue(insns.get(i - 1));
                if (sizeValue.isEmpty() || sizeValue.get() <= 0) {
                    continue;
                }
                int size = sizeValue.get();
                int end = Math.min(insns.size(), i + 2_400);
                if (hasMethodBetween(insns, i, end, "javax/crypto/Cipher", "doFinal", "([B)[B")) {
                    continue;
                }
                Long xorKey = findPreviousStoredLongConstant(insns, i);
                if (xorKey == null) {
                    xorKey = 0L;
                }
                String encrypted = collectInlineLongPoolSegments(insns, i + 2, end, size);
                if (encrypted.length() < size * 8) {
                    continue;
                }
                try {
                    long[] values = new long[size];
                    for (int index = 0; index < size; index++) {
                        byte[] bytes = ZkmAlgorithms.isoBytes(encrypted.substring(index * 8, index * 8 + 8));
                        values[index] = ZkmAlgorithms.bytesToLong(bytes, 0) ^ xorKey;
                    }
                    changes += replaceLocalLongArrayLoads(clinit, store.var, values);
                } catch (Throwable ignored) {
                }
            }
        }
        return changes;
    }

    private static int replaceLocalLongArrayLoads(MethodNode method, int local, long[] values) {
        int changes = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof VarInsnNode load) || load.getOpcode() != ALOAD || load.var != local) {
                continue;
            }
            AbstractInsnNode indexInsn = AsmHelper.nextReal(load);
            AbstractInsnNode arrayLoad = AsmHelper.nextReal(indexInsn);
            Optional<Integer> index = AsmHelper.intValue(indexInsn);
            if (index.isEmpty()
                    || index.get() < 0
                    || index.get() >= values.length
                    || arrayLoad == null
                    || arrayLoad.getOpcode() != LALOAD) {
                continue;
            }
            method.instructions.insertBefore(load, AsmHelper.pushConstant(values[index.get()]));
            AsmHelper.removeInclusive(method.instructions, load, arrayLoad);
            changes++;
        }
        return changes;
    }

    private static String collectInlineLongPoolSegments(List<AbstractInsnNode> insns, int start, int end, int expectedLongs) {
        StringBuilder encrypted = new StringBuilder(expectedLongs * 8);
        for (int i = start; i >= 0 && i < end && i < insns.size(); i++) {
            if (insns.get(i) instanceof LdcInsnNode ldc
                    && ldc.cst instanceof String string
                    && string.length() >= 8
                    && hasIsoGetBytesAfter(insns, i, 90)) {
                int usable = Math.min(string.length() / 8 * 8, expectedLongs * 8 - encrypted.length());
                encrypted.append(string, 0, usable);
                if (encrypted.length() >= expectedLongs * 8) {
                    break;
                }
            }
        }
        return encrypted.toString();
    }

    private static Long findPreviousStoredLongConstant(List<AbstractInsnNode> insns, int index) {
        for (int i = index - 1; i >= 0 && i >= index - 30; i--) {
            Optional<Long> value = AsmHelper.longValue(insns.get(i));
            if (value.isPresent()
                    && i + 1 < insns.size()
                    && insns.get(i + 1) instanceof VarInsnNode store
                    && store.getOpcode() == LSTORE) {
                return value.get();
            }
        }
        return null;
    }

    private int interpretStaticInitializers(TransformContext context) {
        int changedFields = 0;
        ConstantInterpreter interpreter = new ConstantInterpreter(context);
        int before = context.knownValues().staticFields().size();
        for (JarClass jarClass : context.classes()) {
            if (!context.isClassExcluded(jarClass)) {
                interpreter.executeStaticInitializer(jarClass.node());
            }
        }
        changedFields += Math.max(0, context.knownValues().staticFields().size() - before);
        return changedFields;
    }

    private int extractInlineXorPools(TransformContext context) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            MethodNode clinit = findClinit(jarClass);
            if (clinit == null || context.isMethodExcluded(jarClass.node(), clinit)) {
                continue;
            }
            int[] keyTable = extractSwitchKeyTable(clinit);
            if (keyTable == null || keyTable.length == 0) {
                continue;
            }

            List<AbstractInsnNode> insns = AsmHelper.realInstructions(clinit);
            List<String> pool = new ArrayList<>();
            for (int i = 0; i < insns.size(); i++) {
                if (!(insns.get(i) instanceof LdcInsnNode ldc) || !(ldc.cst instanceof String encrypted)) {
                    continue;
                }
                if (hasMethodAfter(insns, i, "javax/crypto/Cipher", "doFinal", "([B)[B", 120)) {
                    continue;
                }
                Integer offset = findInitialStringOffset(insns, i);
                Integer key1 = findInlineXorKey(insns, i);
                if (offset == null || key1 == null || offset <= 0 || offset > encrypted.length()) {
                    continue;
                }
                try {
                    for (String segment : ZkmAlgorithms.splitStringPool(encrypted, offset)) {
                        pool.add(ZkmAlgorithms.xorString(segment, key1, keyTable));
                    }
                } catch (Throwable ignored) {
                }
            }

            if (pool.isEmpty()) {
                continue;
            }

            changes += replaceLocalStringPoolLoads(clinit, pool);

            for (int i = 0; i < insns.size(); i++) {
                if (insns.get(i).getOpcode() != AALOAD) {
                    continue;
                }
                Optional<Integer> index = AsmHelper.intValue(i > 0 ? insns.get(i - 1) : null);
                AbstractInsnNode next = i + 1 < insns.size() ? insns.get(i + 1) : null;
                if (index.isPresent()
                        && index.get() >= 0
                        && index.get() < pool.size()
                        && next instanceof FieldInsnNode put
                        && put.getOpcode() == PUTSTATIC
                        && put.desc.equals("Ljava/lang/String;")) {
                    if (context.isFieldExcluded(put.owner, put.name, put.desc)) {
                        continue;
                    }
                    if (putStaticIfAbsent(context, put, pool.get(index.get()))) {
                        changes++;
                    }
                }
            }
        }
        return changes;
    }

    private static int replaceLocalStringPoolLoads(MethodNode method, List<String> pool) {
        int changes = 0;
        if (pool.isEmpty()) {
            return 0;
        }
        List<Integer> locals = findStringPoolLocals(method, pool.size());
        if (locals.isEmpty()) {
            return 0;
        }
        for (int local : locals) {
            for (AbstractInsnNode insn : method.instructions.toArray()) {
                if (!(insn instanceof VarInsnNode load) || load.getOpcode() != ALOAD || load.var != local) {
                    continue;
                }
                AbstractInsnNode indexInsn = AsmHelper.nextReal(load);
                AbstractInsnNode arrayLoad = AsmHelper.nextReal(indexInsn);
                Optional<Integer> index = AsmHelper.intValue(indexInsn);
                if (index.isEmpty()
                        || index.get() < 0
                        || index.get() >= pool.size()
                        || arrayLoad == null
                        || arrayLoad.getOpcode() != AALOAD) {
                    continue;
                }
                method.instructions.insertBefore(load, new LdcInsnNode(pool.get(index.get())));
                AsmHelper.removeInclusive(method.instructions, load, arrayLoad);
                changes++;
            }
        }
        return changes;
    }

    private static List<Integer> findStringPoolLocals(MethodNode method, int size) {
        List<Integer> locals = new ArrayList<>();
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof TypeInsnNode array)
                    || array.getOpcode() != ANEWARRAY
                    || !array.desc.equals("java/lang/String")) {
                continue;
            }
            Optional<Integer> arraySize = AsmHelper.intValue(AsmHelper.previousReal(array));
            AbstractInsnNode storeInsn = AsmHelper.nextReal(array);
            if (arraySize.isPresent()
                    && arraySize.get() == size
                    && storeInsn instanceof VarInsnNode store
                    && store.getOpcode() == ASTORE
                    && !locals.contains(store.var)) {
                locals.add(store.var);
            }
        }
        return locals;
    }

    private int extractDesPools(TransformContext context) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            MethodNode clinit = findClinit(jarClass);
            if (clinit == null || context.isMethodExcluded(jarClass.node(), clinit)) {
                continue;
            }

            List<AbstractInsnNode> insns = AsmHelper.realInstructions(clinit);
            Map<Integer, Long> longLocals = extractKnownLongLocals(context, insns);
            changes += extractDesLongArrayBuilders(context, insns, longLocals);
            changes += extractDesStringPools(context, insns, longLocals);
            changes += extractDesLongPools(context, insns, longLocals);
        }
        return changes;
    }

    private int extractDesLongArrayBuilders(TransformContext context, List<AbstractInsnNode> insns, Map<Integer, Long> longLocals) {
        int changes = 0;
        for (int i = 1; i + 1 < insns.size(); i++) {
            if (!(insns.get(i) instanceof IntInsnNode newArray)
                    || newArray.getOpcode() != NEWARRAY
                    || newArray.operand != T_LONG
                    || !(insns.get(i + 1) instanceof VarInsnNode store)
                    || store.getOpcode() != ASTORE) {
                continue;
            }
            Optional<Integer> sizeValue = AsmHelper.intValue(insns.get(i - 1));
            if (sizeValue.isEmpty() || sizeValue.get() <= 0) {
                continue;
            }
            int size = sizeValue.get();
            FieldInsnNode put = findPutstaticOfLocalAfter(insns, i, store.var, "[J", 2_400);
            if (put == null) {
                continue;
            }
            if (context.isFieldExcluded(put.owner, put.name, put.desc)) {
                continue;
            }
            Long key = findLastLongLocalValue(insns, longLocals, i);
            if (key == null) {
                continue;
            }
            int end = insns.indexOf(put);
            String encrypted = collectLongPoolStringSegments(insns, i + 2, end);
            if (encrypted.length() < size * 8) {
                continue;
            }
            try {
                long[] values = new long[size];
                for (int index = 0; index < values.length; index++) {
                    byte[] bytes = ZkmAlgorithms.isoBytes(encrypted.substring(index * 8, index * 8 + 8));
                    byte[] decrypted = ZkmAlgorithms.decryptDesBytes(bytes, key, "DES/CBC/NoPadding");
                    values[index] = ZkmAlgorithms.bytesToLong(decrypted, 0);
                }
                if (putStaticIfAbsent(context, put, values)) {
                    changes++;
                }
            } catch (Exception ignored) {
            }
        }
        return changes;
    }

    private static String collectLongPoolStringSegments(List<AbstractInsnNode> insns, int start, int end) {
        StringBuilder encrypted = new StringBuilder();
        for (int i = start; i >= 0 && i < end && i < insns.size(); i++) {
            if (insns.get(i) instanceof LdcInsnNode ldc
                    && ldc.cst instanceof String string
                    && string.length() >= 8
                    && hasIsoGetBytesAfter(insns, i, 40)) {
                encrypted.append(string, 0, string.length() / 8 * 8);
            }
        }
        return encrypted.toString();
    }

    private static ArrayLocal findPreviousLongArrayLocal(List<AbstractInsnNode> insns, int index) {
        for (int i = index - 1; i >= 0 && i >= index - 40; i--) {
            if (insns.get(i) instanceof IntInsnNode newArray
                    && newArray.getOpcode() == NEWARRAY
                    && newArray.operand == T_LONG
                    && i + 1 < insns.size()
                    && insns.get(i + 1) instanceof VarInsnNode store
                    && store.getOpcode() == ASTORE) {
                Optional<Integer> size = AsmHelper.intValue(i > 0 ? insns.get(i - 1) : null);
                if (size.isPresent() && size.get() > 0) {
                    return new ArrayLocal(store.var, size.get());
                }
            }
        }
        return null;
    }

    private static boolean hasIsoGetBytesAfter(List<AbstractInsnNode> insns, int index, int max) {
        for (int i = index + 1; i < insns.size() && i <= index + max; i++) {
            if (insns.get(i) instanceof LdcInsnNode ldc
                    && "ISO-8859-1".equals(ldc.cst)
                    && i + 1 < insns.size()
                    && insns.get(i + 1) instanceof MethodInsnNode call
                    && call.getOpcode() == INVOKEVIRTUAL
                    && call.owner.equals("java/lang/String")
                    && call.name.equals("getBytes")
                    && call.desc.equals("(Ljava/lang/String;)[B")) {
                return true;
            }
        }
        return false;
    }

    private static FieldInsnNode findPutstaticOfLocalAfter(List<AbstractInsnNode> insns, int index, int local, String desc, int max) {
        for (int i = index + 1; i + 1 < insns.size() && i <= index + max; i++) {
            if (insns.get(i) instanceof VarInsnNode load
                    && load.getOpcode() == ALOAD
                    && load.var == local
                    && insns.get(i + 1) instanceof FieldInsnNode put
                    && put.getOpcode() == PUTSTATIC
                    && put.desc.equals(desc)) {
                return put;
            }
        }
        return null;
    }

    private Map<Integer, Long> extractKnownLongLocals(TransformContext context, List<AbstractInsnNode> insns) {
        Map<Integer, Long> result = new HashMap<>();
        for (int i = 0; i + 3 < insns.size(); i++) {
            if (insns.get(i) instanceof FieldInsnNode field
                    && field.getOpcode() == GETSTATIC
                    && field.desc.equals("J")
                    && insns.get(i + 2).getOpcode() == LXOR
                    && insns.get(i + 3) instanceof VarInsnNode store
                    && store.getOpcode() == LSTORE) {
                Optional<Object> known = context.knownValues().getStatic(field.owner, field.name, field.desc);
                Optional<Long> xor = AsmHelper.longValue(insns.get(i + 1));
                if (known.isPresent() && known.get() instanceof Long base && xor.isPresent()) {
                    result.put(store.var, base ^ xor.get());
                }
            }
            if (AsmHelper.longValue(insns.get(i)).isPresent()
                    && insns.get(i + 1) instanceof VarInsnNode store
                    && store.getOpcode() == LSTORE) {
                result.put(store.var, AsmHelper.longValue(insns.get(i)).get());
            }
        }
        return result;
    }

    private int extractDesStringPools(TransformContext context, List<AbstractInsnNode> insns, Map<Integer, Long> longLocals) {
        int changes = 0;
        for (int i = 0; i < insns.size(); i++) {
            if (!(insns.get(i) instanceof LdcInsnNode ldc) || !(ldc.cst instanceof String encrypted)) {
                continue;
            }
            if (!hasMethodAfter(insns, i, "javax/crypto/Cipher", "doFinal", "([B)[B", 120)) {
                continue;
            }
            FieldInsnNode put = findPutstaticAfter(insns, i, "[Ljava/lang/String;", 120);
            if (put == null) {
                continue;
            }
            if (context.isFieldExcluded(put.owner, put.name, put.desc)) {
                continue;
            }
            Integer offset = findInitialStringOffset(insns, i);
            Integer size = findPreviousArraySize(insns, i, ANEWARRAY);
            Long key = findLastLongLocalValue(insns, longLocals, i);
            if (offset == null || size == null || key == null) {
                continue;
            }

            try {
                List<String> segments = ZkmAlgorithms.splitStringPool(encrypted, offset);
                if (segments.size() < size) {
                    continue;
                }
                String[] pool = new String[size];
                for (int s = 0; s < size; s++) {
                    pool[s] = ZkmAlgorithms.decryptDesString(segments.get(s), key, "DES/CBC/PKCS5Padding");
                }
                if (putStaticIfAbsent(context, put, pool)) {
                    changes++;
                }
            } catch (Exception ignored) {
            }
        }
        return changes;
    }

    private int extractDesLongPools(TransformContext context, List<AbstractInsnNode> insns, Map<Integer, Long> longLocals) {
        int changes = 0;
        for (int i = 0; i < insns.size(); i++) {
            if (!(insns.get(i) instanceof LdcInsnNode ldc) || !(ldc.cst instanceof String encrypted)) {
                continue;
            }
            FieldInsnNode put = findPutstaticAfter(insns, i, "[J", 220);
            if (put == null || !hasStringBefore(insns, i, "DES/CBC/NoPadding", 120)) {
                continue;
            }
            if (context.isFieldExcluded(put.owner, put.name, put.desc)) {
                continue;
            }
            Integer size = findPreviousPrimitiveArraySize(insns, i, T_LONG);
            Long key = findLastLongLocalValue(insns, longLocals, i);
            if (size == null || key == null || encrypted.length() < size * 8) {
                continue;
            }

            try {
                long[] values = new long[size];
                for (int s = 0; s < size; s++) {
                    byte[] bytes = ZkmAlgorithms.isoBytes(encrypted.substring(s * 8, s * 8 + 8));
                    byte[] decrypted = ZkmAlgorithms.decryptDesBytes(bytes, key, "DES/CBC/NoPadding");
                    values[s] = ZkmAlgorithms.bytesToLong(decrypted, 0);
                }
                if (putStaticIfAbsent(context, put, values)) {
                    changes++;
                }
            } catch (Exception ignored) {
            }
        }
        return changes;
    }

    private int replaceKnownArrayLoads(TransformContext context) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof FieldInsnNode field) || field.getOpcode() != GETSTATIC || !field.desc.startsWith("[")) {
                        continue;
                    }
                    if (context.isFieldExcluded(field.owner, field.name, field.desc)) {
                        continue;
                    }
                    AbstractInsnNode indexInsn = AsmHelper.nextReal(field);
                    AbstractInsnNode arrayLoad = AsmHelper.nextReal(indexInsn);
                    Optional<Integer> index = AsmHelper.intValue(indexInsn);
                    if (index.isEmpty() || arrayLoad == null) {
                        continue;
                    }
                    Optional<Object> known = context.knownValues().getStatic(field.owner, field.name, field.desc);
                    if (known.isEmpty()) {
                        continue;
                    }
                    Object value = getArrayValue(known.get(), index.get(), arrayLoad.getOpcode());
                    if (value == null || !canInline(value)) {
                        continue;
                    }
                    InsnList replacement = new InsnList();
                    replacement.add(AsmHelper.pushConstant(value));
                    method.instructions.insertBefore(field, replacement);
                    AsmHelper.removeInclusive(method.instructions, field, arrayLoad);
                    changes++;
                }
            }
        }
        return changes;
    }

    private static boolean putStaticIfAbsent(TransformContext context, FieldInsnNode field, Object value) {
        if (context.knownValues().getStatic(field.owner, field.name, field.desc).isPresent()) {
            return false;
        }
        return context.knownValues().putStatic(field.owner, field.name, field.desc, value);
    }

    private int replaceLocalPoolFieldStores(TransformContext context) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (insn.getOpcode() != AALOAD) {
                        continue;
                    }
                    AbstractInsnNode indexInsn = AsmHelper.previousReal(insn);
                    AbstractInsnNode dupInsn = AsmHelper.previousReal(indexInsn);
                    AbstractInsnNode next = AsmHelper.nextReal(insn);
                    if (indexInsn == null || dupInsn == null || dupInsn.getOpcode() != DUP) {
                        continue;
                    }
                    Optional<Integer> index = AsmHelper.intValue(indexInsn);
                    if (index.isEmpty() || !(next instanceof FieldInsnNode put) || put.getOpcode() != PUTSTATIC || !put.desc.equals("Ljava/lang/String;")) {
                        continue;
                    }
                    if (context.isFieldExcluded(put.owner, put.name, put.desc)) {
                        continue;
                    }
                    Optional<Object> known = context.knownValues().getStatic(put.owner, put.name, put.desc);
                    if (known.isEmpty() || !(known.get() instanceof String value)) {
                        continue;
                    }
                    InsnList replacement = new InsnList();
                    replacement.add(new LdcInsnNode(value));
                    method.instructions.insertBefore(dupInsn, replacement);
                    AsmHelper.removeInclusive(method.instructions, dupInsn, insn);
                    changes++;
                }
            }
        }
        return changes;
    }

    private int replaceConstantStringInvocations(TransformContext context) {
        Map<String, DesStringMethod> stringMethods = new HashMap<>();
        Map<String, DesIntMethod> intMethods = new HashMap<>();
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                detectDesStringMethod(method).ifPresent(info -> stringMethods.put(methodKey(jarClass.node().name, method), info));
                detectDesIntMethod(method).ifPresent(info -> intMethods.put(methodKey(jarClass.node().name, method), info));
            }
        }

        int changes = 0;
        ConstantInterpreter interpreter = new ConstantInterpreter(context, 20_000);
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
                    Type[] args = Type.getArgumentTypes(call.desc);
                    Type ret = Type.getReturnType(call.desc);
                    ArgumentConstants constants = collectArgumentConstants(context, method, call, args);
                    if (constants == null) {
                        continue;
                    }

                    Object value = null;
                    DesStringMethod stringMethod = stringMethods.get(methodKey(call.owner, call.name, call.desc));
                    if (stringMethod != null && constants.values.length == 2
                            && constants.values[0] instanceof Integer first
                            && constants.values[1] instanceof Long second) {
                        value = stringMethod.decrypt(context, first, second);
                    }

                    if (value == null) {
                        DesIntMethod intMethod = intMethods.get(methodKey(call.owner, call.name, call.desc));
                        if (intMethod != null && constants.values.length == 2
                                && constants.values[0] instanceof Integer first
                                && constants.values[1] instanceof Long second) {
                            value = intMethod.decrypt(context, first, second);
                        }
                    }

                    if (value == null && canInlineReturn(ret)) {
                        Optional<MethodNode> target = context.findMethod(call.owner, call.name, call.desc);
                        if (target.isPresent() && target.get().instructions.size() < 700) {
                            ClassNode targetOwner = context.findClass(call.owner).orElse(jarClass.node());
                            ConstantInterpreter.Result result = interpreter.executeMethod(targetOwner, target.get(), constants.values);
                            if (result.completed && result.returnValue != null && canInline(result.returnValue)) {
                                value = result.returnValue;
                            }
                        }
                    }

                    if (value != null && canInline(value)) {
                        InsnList replacement = new InsnList();
                        replacement.add(AsmHelper.pushConstant(value));
                        AbstractInsnNode first = constants.firstInsn == null ? call : constants.firstInsn;
                        method.instructions.insertBefore(first, replacement);
                        AsmHelper.removeInclusive(method.instructions, first, call);
                        changes++;
                    }
                }
            }
        }
        return changes;
    }

    private Optional<DesStringMethod> detectDesStringMethod(MethodNode method) {
        if (!method.desc.equals("(IJ)Ljava/lang/String;")) {
            return Optional.empty();
        }
        FieldInsnNode encryptedField = null;
        Integer xor = null;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof FieldInsnNode field && field.getOpcode() == GETSTATIC && field.desc.equals("[Ljava/lang/String;")) {
                encryptedField = field;
            }
            if (insn.getOpcode() == IXOR) {
                AbstractInsnNode prev = AsmHelper.previousReal(insn);
                Optional<Integer> value = AsmHelper.intValue(prev);
                if (value.isPresent()) {
                    xor = value.get();
                }
            }
        }
        if (encryptedField == null || xor == null || !containsString(method, "DES/CBC/PKCS5Padding")) {
            return Optional.empty();
        }
        return Optional.of(new DesStringMethod(encryptedField.owner, encryptedField.name, encryptedField.desc, xor));
    }

    private Optional<DesIntMethod> detectDesIntMethod(MethodNode method) {
        if (!method.desc.equals("(IJ)I")) {
            return Optional.empty();
        }
        FieldInsnNode encryptedField = null;
        Integer xor = null;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof FieldInsnNode field && field.getOpcode() == GETSTATIC && field.desc.equals("[J")) {
                encryptedField = field;
            }
            if (insn.getOpcode() == IXOR) {
                AbstractInsnNode prev = AsmHelper.previousReal(insn);
                Optional<Integer> value = AsmHelper.intValue(prev);
                if (value.isPresent()) {
                    xor = value.get();
                }
            }
        }
        if (encryptedField == null || xor == null || !containsString(method, "DES/CBC/NoPadding")) {
            return Optional.empty();
        }
        return Optional.of(new DesIntMethod(encryptedField.owner, encryptedField.name, encryptedField.desc, xor));
    }

    private static boolean containsString(MethodNode method, String value) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof LdcInsnNode ldc && value.equals(ldc.cst)) {
                return true;
            }
        }
        return false;
    }

    private static ArgumentConstants collectArgumentConstants(TransformContext context, MethodNode method, MethodInsnNode call, Type[] args) {
        ValueResolver.Arguments arguments = ValueResolver.collectArguments(context, method, call, args);
        return arguments == null ? null : new ArgumentConstants(arguments.firstInsn(), arguments.values());
    }

    private static boolean canInlineReturn(Type ret) {
        return switch (ret.getSort()) {
            case Type.BOOLEAN, Type.BYTE, Type.CHAR, Type.SHORT, Type.INT, Type.LONG, Type.FLOAT, Type.DOUBLE, Type.OBJECT -> true;
            default -> false;
        };
    }

    private static Object getArrayValue(Object array, int index, int opcode) {
        try {
            if (opcode == AALOAD && array instanceof Object[] values) {
                return values[index];
            }
            if (opcode == LALOAD && array instanceof long[] values) {
                return values[index];
            }
            if (opcode == IALOAD && array instanceof int[] values) {
                return values[index];
            }
            if (opcode == BALOAD && array instanceof byte[] values) {
                return (int) values[index];
            }
            if (opcode == BALOAD && array instanceof boolean[] values) {
                return values[index] ? 1 : 0;
            }
            if (opcode == CALOAD && array instanceof char[] values) {
                return (int) values[index];
            }
            if (opcode == SALOAD && array instanceof short[] values) {
                return (int) values[index];
            }
            if (opcode == FALOAD && array instanceof float[] values) {
                return values[index];
            }
            if (opcode == DALOAD && array instanceof double[] values) {
                return values[index];
            }
        } catch (Throwable ignored) {
        }
        return null;
    }

    private static boolean canInline(Object value) {
        return value instanceof String
                || value instanceof Integer
                || value instanceof Long
                || value instanceof Float
                || value instanceof Double
                || value instanceof Boolean
                || value instanceof Byte
                || value instanceof Short
                || value instanceof Character;
    }

    private static boolean hasMethodAfter(List<AbstractInsnNode> insns, int index, String owner, String name, String desc, int max) {
        for (int i = index + 1; i < insns.size() && i <= index + max; i++) {
            if (insns.get(i) instanceof MethodInsnNode method
                    && method.owner.equals(owner)
                    && method.name.equals(name)
                    && method.desc.equals(desc)) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasMethodBetween(List<AbstractInsnNode> insns, int start, int end, String owner, String name, String desc) {
        for (int i = Math.max(0, start); i >= 0 && i < end && i < insns.size(); i++) {
            if (insns.get(i) instanceof MethodInsnNode method
                    && method.owner.equals(owner)
                    && method.name.equals(name)
                    && method.desc.equals(desc)) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasStringBefore(List<AbstractInsnNode> insns, int index, String value, int max) {
        for (int i = index - 1; i >= 0 && i >= index - max; i--) {
            if (insns.get(i) instanceof LdcInsnNode ldc && value.equals(ldc.cst)) {
                return true;
            }
        }
        return false;
    }

    private static FieldInsnNode findPutstaticAfter(List<AbstractInsnNode> insns, int index, String desc, int max) {
        for (int i = index + 1; i < insns.size() && i <= index + max; i++) {
            if (insns.get(i) instanceof FieldInsnNode field && field.getOpcode() == PUTSTATIC && field.desc.equals(desc)) {
                return field;
            }
        }
        return null;
    }

    private static Integer findInitialStringOffset(List<AbstractInsnNode> insns, int index) {
        for (int i = index + 1; i < insns.size() && i <= index + 30; i++) {
            Optional<Integer> value = AsmHelper.intValue(insns.get(i));
            if (value.isPresent()
                    && i + 1 < insns.size()
                    && insns.get(i + 1) instanceof VarInsnNode store
                    && store.getOpcode() == ISTORE
                    && value.get() > 0) {
                return value.get();
            }
        }
        return null;
    }

    private static Integer findInlineXorKey(List<AbstractInsnNode> insns, int index) {
        for (int i = index + 1; i < insns.size() && i <= index + 45; i++) {
            Optional<Integer> value = AsmHelper.intValue(insns.get(i));
            if (value.isPresent()
                    && i + 1 < insns.size()
                    && insns.get(i + 1) instanceof IincInsnNode) {
                return value.get();
            }
        }
        return null;
    }

    private static int[] extractSwitchKeyTable(MethodNode method) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof TableSwitchInsnNode table && table.min == 0 && table.labels.size() >= 2 && table.labels.size() <= 16) {
                int[] keys = new int[table.labels.size() + 1];
                boolean ok = true;
                for (int i = 0; i < table.labels.size(); i++) {
                    Optional<Integer> value = AsmHelper.intValue(AsmHelper.nextReal(table.labels.get(i)));
                    if (value.isEmpty()) {
                        ok = false;
                        break;
                    }
                    keys[i] = value.get();
                }
                Optional<Integer> defaultValue = AsmHelper.intValue(AsmHelper.nextReal(table.dflt));
                if (ok && defaultValue.isPresent()) {
                    keys[keys.length - 1] = defaultValue.get();
                    return keys;
                }
            }
        }
        return null;
    }

    private static Integer findPreviousArraySize(List<AbstractInsnNode> insns, int index, int opcode) {
        for (int i = index - 1; i >= 0 && i >= index - 80; i--) {
            if (insns.get(i).getOpcode() == opcode) {
                Optional<Integer> value = AsmHelper.intValue(i > 0 ? insns.get(i - 1) : null);
                if (value.isPresent()) {
                    return value.get();
                }
            }
        }
        return null;
    }

    private static Integer findPreviousPrimitiveArraySize(List<AbstractInsnNode> insns, int index, int operand) {
        for (int i = index - 1; i >= 0 && i >= index - 120; i--) {
            if (insns.get(i) instanceof IntInsnNode newArray && newArray.getOpcode() == NEWARRAY && newArray.operand == operand) {
                Optional<Integer> value = AsmHelper.intValue(i > 0 ? insns.get(i - 1) : null);
                if (value.isPresent()) {
                    return value.get();
                }
            }
        }
        return null;
    }

    private static Long findLastLongLocalValue(List<AbstractInsnNode> insns, Map<Integer, Long> longLocals, int index) {
        for (int i = index - 1; i >= 0; i--) {
            if (insns.get(i) instanceof VarInsnNode var && var.getOpcode() == LLOAD && longLocals.containsKey(var.var)) {
                return longLocals.get(var.var);
            }
        }
        if (longLocals.size() == 1) {
            return longLocals.values().iterator().next();
        }
        return null;
    }

    private static MethodNode findClinit(JarClass jarClass) {
        for (MethodNode method : jarClass.node().methods) {
            if (method.name.equals("<clinit>") && method.desc.equals("()V")) {
                return method;
            }
        }
        return null;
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

        ArgumentConstants(AbstractInsnNode firstInsn, Object[] values) {
            this.firstInsn = firstInsn;
            this.values = values;
        }
    }

    private record ArrayLocal(int var, int size) {
    }

    private static final class DesStringMethod {
        final String arrayOwner;
        final String arrayName;
        final String arrayDesc;
        final int indexXor;

        DesStringMethod(String arrayOwner, String arrayName, String arrayDesc, int indexXor) {
            this.arrayOwner = arrayOwner;
            this.arrayName = arrayName;
            this.arrayDesc = arrayDesc;
            this.indexXor = indexXor;
        }

        String decrypt(TransformContext context, int first, long key) {
            Optional<Object> known = context.knownValues().getStatic(arrayOwner, arrayName, arrayDesc);
            if (known.isEmpty() || !(known.get() instanceof String[] encrypted)) {
                return null;
            }
            int index = first ^ (int) (key & 32767L) ^ indexXor;
            if (index < 0 || index >= encrypted.length || encrypted[index] == null) {
                return null;
            }
            try {
                return ZkmAlgorithms.decryptDesString(encrypted[index], key, "DES/CBC/PKCS5Padding");
            } catch (Exception ignored) {
                return null;
            }
        }
    }

    private static final class DesIntMethod {
        final String arrayOwner;
        final String arrayName;
        final String arrayDesc;
        final int indexXor;

        DesIntMethod(String arrayOwner, String arrayName, String arrayDesc, int indexXor) {
            this.arrayOwner = arrayOwner;
            this.arrayName = arrayName;
            this.arrayDesc = arrayDesc;
            this.indexXor = indexXor;
        }

        Integer decrypt(TransformContext context, int first, long key) {
            Optional<Object> known = context.knownValues().getStatic(arrayOwner, arrayName, arrayDesc);
            if (known.isEmpty() || !(known.get() instanceof long[] encrypted)) {
                return null;
            }
            int index = first ^ (int) (key & 32767L) ^ indexXor;
            if (index < 0 || index >= encrypted.length) {
                return null;
            }
            try {
                byte[] decrypted = ZkmAlgorithms.decryptDesBytes(ZkmAlgorithms.longToBytes(encrypted[index]), key, "DES/CBC/NoPadding");
                return ((decrypted[4] & 255) << 24)
                        | ((decrypted[5] & 255) << 16)
                        | ((decrypted[6] & 255) << 8)
                        | (decrypted[7] & 255);
            } catch (Exception ignored) {
                return null;
            }
        }
    }
}
