package dev.nhcm.transforms;

import dev.nhcm.analysis.ReferenceCounter;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.Iterator;

public final class DeadZkmArtifactTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "dead-zkm-artifacts";
    }

    @Override
    public int transform(TransformContext context) {
        int total = 0;
        int passChanges;
        int passes = 0;
        do {
            passChanges = removeOwnClinitIgnoredReads(context);
            ReferenceCounter.Usage usage = ReferenceCounter.scan(context);
            passChanges += promoteKnownFinalScalars(context, usage);
            usage = ReferenceCounter.scan(context);
            passChanges += removeDeadMethods(context, usage);
            usage = ReferenceCounter.scan(context);
            passChanges += discardDeadFieldStores(context, usage);
            usage = ReferenceCounter.scan(context);
            passChanges += removeDeadFields(context, usage);
            total += passChanges;
        } while (passChanges > 0 && ++passes < 6);
        return total;
    }

    private static int removeOwnClinitIgnoredReads(TransformContext context) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (!method.name.equals("<clinit>") || context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode instruction : method.instructions.toArray()) {
                    if (!(instruction instanceof FieldInsnNode field)
                            || field.getOpcode() != GETSTATIC
                            || !field.owner.equals(jarClass.node().name)
                            || !(field.getNext() instanceof InsnNode pop)
                            || pop.getOpcode() != (Type.getType(field.desc).getSize() == 2 ? POP2 : POP)) {
                        continue;
                    }
                    FieldNode fieldNode = findField(jarClass, field.name, field.desc);
                    if (fieldNode == null || !isArtifactField(context, field.owner, fieldNode)) {
                        continue;
                    }
                    method.instructions.remove(pop);
                    method.instructions.remove(field);
                    changes++;
                }
            }
        }
        return changes;
    }

    private static int promoteKnownFinalScalars(TransformContext context, ReferenceCounter.Usage usage) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            MethodNode clinit = null;
            for (MethodNode method : jarClass.node().methods) {
                if (method.name.equals("<clinit>") && method.desc.equals("()V")) {
                    clinit = method;
                    break;
                }
            }
            if (clinit == null || context.isMethodExcluded(jarClass.node(), clinit)) {
                continue;
            }
            for (AbstractInsnNode instruction : clinit.instructions.toArray()) {
                if (!(instruction instanceof FieldInsnNode put)
                        || put.getOpcode() != PUTSTATIC
                        || !put.owner.equals(jarClass.node().name)
                        || usage.fieldWrites(put.owner, put.name, put.desc) != 1
                        || context.isFieldExcluded(put.owner, put.name, put.desc)) {
                    continue;
                }
                FieldNode field = findField(jarClass, put.name, put.desc);
                if (field == null
                        || (field.access & (ACC_STATIC | ACC_FINAL)) != (ACC_STATIC | ACC_FINAL)
                        || field.value != null
                        || !supportsConstantValue(field.desc)
                        || hasReadBefore(clinit, put)) {
                    continue;
                }
                java.util.Optional<Object> known = context.knownValues().getStatic(
                        put.owner, put.name, put.desc);
                if (known.isEmpty() || !constantValueCompatible(put.desc, known.get())) {
                    continue;
                }
                field.value = normalizeConstantValue(put.desc, known.get());
                clinit.instructions.insertBefore(put,
                        new InsnNode(Type.getType(put.desc).getSize() == 2 ? POP2 : POP));
                clinit.instructions.remove(put);
                changes++;
            }
        }
        return changes;
    }

    private static boolean hasReadBefore(MethodNode clinit, FieldInsnNode put) {
        for (AbstractInsnNode instruction = clinit.instructions.getFirst();
             instruction != null && instruction != put;
             instruction = instruction.getNext()) {
            if (instruction instanceof FieldInsnNode read
                    && read.getOpcode() == GETSTATIC
                    && read.owner.equals(put.owner)
                    && read.name.equals(put.name)
                    && read.desc.equals(put.desc)) {
                return true;
            }
        }
        return false;
    }

    private static boolean supportsConstantValue(String desc) {
        return switch (desc) {
            case "Z", "B", "C", "S", "I", "J", "F", "D", "Ljava/lang/String;" -> true;
            default -> false;
        };
    }

    private static boolean constantValueCompatible(String desc, Object value) {
        return switch (desc) {
            case "Z", "B", "C", "S", "I" -> value instanceof Integer
                    || value instanceof Boolean || value instanceof Byte
                    || value instanceof Character || value instanceof Short;
            case "J" -> value instanceof Long;
            case "F" -> value instanceof Float;
            case "D" -> value instanceof Double;
            case "Ljava/lang/String;" -> value instanceof String;
            default -> false;
        };
    }

    private static Object normalizeConstantValue(String desc, Object value) {
        if (desc.equals("Z")) {
            return value instanceof Boolean bool ? (bool ? 1 : 0) : ((Number) value).intValue() != 0 ? 1 : 0;
        }
        if (desc.equals("C")) {
            return value instanceof Character character ? (int) character : (int) (char) ((Number) value).intValue();
        }
        if (desc.equals("B")) {
            return (int) ((Number) value).byteValue();
        }
        if (desc.equals("S")) {
            return (int) ((Number) value).shortValue();
        }
        return value;
    }

    private int removeDeadMethods(TransformContext context, ReferenceCounter.Usage usage) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            Iterator<MethodNode> iterator = jarClass.node().methods.iterator();
            while (iterator.hasNext()) {
                MethodNode method = iterator.next();
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                boolean generated = context.isGeneratedHelper(jarClass.node().name, method);
                if (!(isPrivateStatic(method) || context.options().closedWorld && generated)
                        || method.name.equals("<clinit>") || method.name.equals("<init>")) {
                    continue;
                }
                if (usage.methodCalls(jarClass.node().name, method.name, method.desc) != 0
                        || !(generated || context.isZkmArtifactMethod(jarClass.node().name, method.name, method.desc)
                        || isZkmArtifactMethod(method))) {
                    continue;
                }
                iterator.remove();
                changes++;
            }
        }
        return changes;
    }

    private int discardDeadFieldStores(TransformContext context, ReferenceCounter.Usage usage) {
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
                    if (!(insn instanceof FieldInsnNode field) || field.getOpcode() != PUTSTATIC) {
                        continue;
                    }
                    if (context.isFieldExcluded(field.owner, field.name, field.desc)) {
                        continue;
                    }
                    if (!field.owner.equals(jarClass.node().name) || usage.fieldReads(field.owner, field.name, field.desc) != 0) {
                        continue;
                    }
                    FieldNode fieldNode = findField(jarClass, field.name, field.desc);
                    if (fieldNode == null || !isArtifactField(context, field.owner, fieldNode)) {
                        continue;
                    }
                    if (removeRebuiltArtifactStore(context, method, field)) {
                        changes++;
                        continue;
                    }
                    method.instructions.insertBefore(field, new InsnNode(Type.getType(field.desc).getSize() == 2 ? POP2 : POP));
                    method.instructions.remove(field);
                    changes++;
                }
            }
        }
        return changes;
    }

    private static boolean removeRebuiltArtifactStore(TransformContext context,
                                                      MethodNode method,
                                                      FieldInsnNode put) {
        if (!method.name.equals("<clinit>")
                || !method.desc.equals("()V")
                || !context.areStaticPoolsRebuilt(put.owner)) {
            return false;
        }
        AbstractInsnNode start = rebuiltValueStart(put);
        if (start == null) {
            return false;
        }
        AsmHelper.removeInclusive(method.instructions, start, put);
        return true;
    }

    private static AbstractInsnNode rebuiltValueStart(FieldInsnNode put) {
        AbstractInsnNode producer = AsmHelper.previousReal(put);
        if (producer == null) {
            return null;
        }
        if (producer.getOpcode() == ACONST_NULL
                || AsmHelper.constantValue(producer).isPresent()) {
            return producer;
        }
        if (producer instanceof MethodInsnNode init
                && init.getOpcode() == INVOKESPECIAL
                && init.owner.equals("java/util/HashMap")
                && init.name.equals("<init>")
                && init.desc.equals("(I)V")) {
            AbstractInsnNode capacity = AsmHelper.previousReal(init);
            AbstractInsnNode dup = AsmHelper.previousReal(capacity);
            AbstractInsnNode allocation = AsmHelper.previousReal(dup);
            if (AsmHelper.intValue(capacity).isPresent()
                    && dup != null && dup.getOpcode() == DUP
                    && allocation instanceof TypeInsnNode type
                    && type.getOpcode() == NEW
                    && type.desc.equals("java/util/HashMap")) {
                return allocation;
            }
            return null;
        }
        if (!put.desc.startsWith("[")) {
            return null;
        }
        int scanned = 0;
        for (AbstractInsnNode cursor = producer;
             cursor != null && scanned++ < 10_000;
             cursor = AsmHelper.previousReal(cursor)) {
            if (cursor.getOpcode() == ANEWARRAY || cursor.getOpcode() == NEWARRAY) {
                AbstractInsnNode lengthInsn = AsmHelper.previousReal(cursor);
                java.util.Optional<Integer> length = AsmHelper.intValue(lengthInsn);
                if (length.isPresent()
                        && length.get() >= 0
                        && matchesArrayAllocation(cursor, put.desc)
                        && matchesGeneratedArrayTail(cursor, put, length.get(), put.desc)) {
                    return lengthInsn;
                }
            }
            if (cursor instanceof FieldInsnNode
                    || cursor instanceof MethodInsnNode
                    || cursor instanceof org.objectweb.asm.tree.JumpInsnNode
                    || cursor instanceof org.objectweb.asm.tree.TableSwitchInsnNode
                    || cursor instanceof org.objectweb.asm.tree.LookupSwitchInsnNode
                    || cursor.getOpcode() == RETURN
                    || cursor.getOpcode() == ATHROW) {
                return null;
            }
        }
        return null;
    }

    private static boolean matchesArrayAllocation(AbstractInsnNode allocation, String desc) {
        if (allocation instanceof TypeInsnNode reference
                && allocation.getOpcode() == ANEWARRAY) {
            if (desc.startsWith("[L") && desc.endsWith(";")) {
                return reference.desc.equals(desc.substring(2, desc.length() - 1));
            }
            return desc.startsWith("[[") && reference.desc.equals(desc.substring(1));
        }
        if (!(allocation instanceof org.objectweb.asm.tree.IntInsnNode primitive)
                || allocation.getOpcode() != NEWARRAY) {
            return false;
        }
        int expected = switch (desc) {
            case "[Z" -> T_BOOLEAN;
            case "[B" -> T_BYTE;
            case "[C" -> T_CHAR;
            case "[S" -> T_SHORT;
            case "[I" -> T_INT;
            case "[J" -> T_LONG;
            case "[F" -> T_FLOAT;
            case "[D" -> T_DOUBLE;
            default -> -1;
        };
        return primitive.operand == expected;
    }

    private static boolean matchesGeneratedArrayTail(AbstractInsnNode allocation,
                                                     FieldInsnNode put,
                                                     int length,
                                                     String desc) {
        AbstractInsnNode cursor = AsmHelper.nextReal(allocation);
        if (cursor == put) {
            return true;
        }
        int expectedStore = arrayStoreOpcode(desc);
        if (expectedStore < 0) {
            return false;
        }
        int index = 0;
        while (cursor != null && cursor != put) {
            if (cursor.getOpcode() != DUP) {
                return false;
            }
            AbstractInsnNode indexInsn = AsmHelper.nextReal(cursor);
            AbstractInsnNode valueInsn = AsmHelper.nextReal(indexInsn);
            AbstractInsnNode storeInsn = AsmHelper.nextReal(valueInsn);
            java.util.Optional<Integer> actualIndex = AsmHelper.intValue(indexInsn);
            if (actualIndex.isEmpty()
                    || actualIndex.get() != index
                    || valueInsn == null
                    || valueInsn.getOpcode() != ACONST_NULL
                    && AsmHelper.constantValue(valueInsn).isEmpty()
                    || storeInsn == null
                    || storeInsn.getOpcode() != expectedStore) {
                return false;
            }
            index++;
            cursor = AsmHelper.nextReal(storeInsn);
        }
        return cursor == put && index == length;
    }

    private static int arrayStoreOpcode(String desc) {
        return switch (desc) {
            case "[Z", "[B" -> BASTORE;
            case "[C" -> CASTORE;
            case "[S" -> SASTORE;
            case "[I" -> IASTORE;
            case "[J" -> LASTORE;
            case "[F" -> FASTORE;
            case "[D" -> DASTORE;
            default -> desc.startsWith("[L") || desc.startsWith("[[") ? AASTORE : -1;
        };
    }

    private int removeDeadFields(TransformContext context, ReferenceCounter.Usage usage) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            Iterator<FieldNode> iterator = jarClass.node().fields.iterator();
            while (iterator.hasNext()) {
                FieldNode field = iterator.next();
                if (context.isFieldExcluded(jarClass.node(), field)) {
                    continue;
                }
                if (!isArtifactField(context, jarClass.node().name, field)) {
                    continue;
                }
                if (usage.fieldReads(jarClass.node().name, field.name, field.desc) != 0
                        || usage.fieldWrites(jarClass.node().name, field.name, field.desc) != 0) {
                    continue;
                }
                iterator.remove();
                changes++;
            }
        }
        return changes;
    }

    private static FieldNode findField(JarClass jarClass, String name, String desc) {
        for (FieldNode field : jarClass.node().fields) {
            if (field.name.equals(name) && field.desc.equals(desc)) {
                return field;
            }
        }
        return null;
    }

    private static boolean isPrivateStatic(MethodNode method) {
        return (method.access & ACC_PRIVATE) != 0 && (method.access & ACC_STATIC) != 0;
    }

    private static boolean isArtifactField(TransformContext context, String owner, FieldNode field) {
        return context.isZkmArtifactField(owner, field.name, field.desc);
    }

    private static boolean isZkmArtifactMethod(MethodNode method) {
        if (isExceptionPassthrough(method)) {
            return true;
        }
        if (isInlineStringDecryptor(method)) {
            return true;
        }

        boolean hasCrypto = false;
        boolean hasMethodHandles = false;
        boolean hasReflection = false;
        boolean readsStaticArray = false;
        boolean hasLargeSwitch = false;
        int bitOperations = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof LdcInsnNode ldc && ldc.cst instanceof String value) {
                if (value.startsWith("DES/CBC/")) {
                    hasCrypto = true;
                }
            }
            if (insn instanceof FieldInsnNode field
                    && field.getOpcode() == GETSTATIC
                    && field.desc.startsWith("[")) {
                readsStaticArray = true;
            }
            if (insn instanceof org.objectweb.asm.tree.TableSwitchInsnNode table) {
                hasLargeSwitch |= table.labels.size() >= 16;
            }
            if (insn instanceof org.objectweb.asm.tree.LookupSwitchInsnNode lookup) {
                hasLargeSwitch |= lookup.labels.size() >= 16;
            }
            int opcode = insn.getOpcode();
            if (opcode == IXOR || opcode == LXOR
                    || opcode == IAND || opcode == LAND
                    || opcode == IOR || opcode == LOR
                    || opcode == ISHL || opcode == LSHL
                    || opcode == ISHR || opcode == LSHR
                    || opcode == IUSHR || opcode == LUSHR) {
                bitOperations++;
            }
            if (insn instanceof MethodInsnNode call) {
                if (call.owner.startsWith("javax/crypto/")) {
                    hasCrypto = true;
                }
                if (call.owner.startsWith("java/lang/invoke/")) {
                    hasMethodHandles = true;
                }
                if (call.owner.startsWith("java/lang/reflect/")) {
                    hasReflection = true;
                }
            }
        }
        return hasCrypto
                || hasMethodHandles
                || hasReflection
                || readsStaticArray && hasLargeSwitch && bitOperations >= 3;
    }

    private static boolean isInlineStringDecryptor(MethodNode method) {
        if (Type.getReturnType(method.desc).getSort() != Type.OBJECT
                || !Type.getReturnType(method.desc).getInternalName().equals("java/lang/String")
                || Type.getArgumentTypes(method.desc).length < 2) {
            return false;
        }
        boolean readsStringArray = false;
        boolean chars = false;
        boolean keySwitch = false;
        boolean xor = false;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof FieldInsnNode field
                    && field.getOpcode() == GETSTATIC
                    && field.desc.equals("[Ljava/lang/String;")) {
                readsStringArray = true;
            } else if (insn instanceof MethodInsnNode call
                    && call.owner.equals("java/lang/String")
                    && call.name.equals("toCharArray")
                    && call.desc.equals("()[C")) {
                chars = true;
            } else if (insn instanceof org.objectweb.asm.tree.TableSwitchInsnNode
                    || insn instanceof org.objectweb.asm.tree.LookupSwitchInsnNode) {
                keySwitch = true;
            } else if (insn.getOpcode() == IXOR) {
                xor = true;
            }
        }
        return readsStringArray && chars && keySwitch && xor;
    }

    private static boolean isExceptionPassthrough(MethodNode method) {
        String throwableType = sameObjectArgumentAndReturn(method.desc);
        if (throwableType == null || !isThrowableLike(throwableType)) {
            return false;
        }
        java.util.List<AbstractInsnNode> insns = dev.nhcm.util.AsmHelper.realInstructions(method);
        return insns.size() == 2
                && insns.get(0) instanceof VarInsnNode load
                && load.getOpcode() == ALOAD
                && load.var == 0
                && insns.get(1).getOpcode() == ARETURN;
    }

    private static String sameObjectArgumentAndReturn(String desc) {
        int endArg = desc.indexOf(';');
        int close = desc.indexOf(')');
        if (!desc.startsWith("(L") || endArg < 0 || close != endArg + 1 || close + 1 >= desc.length()) {
            return null;
        }
        String arg = desc.substring(2, endArg);
        String ret = desc.substring(close + 1);
        return ret.equals("L" + arg + ";") ? arg : null;
    }

    private static boolean isThrowableLike(String internalName) {
        return internalName.equals("java/lang/Throwable")
                || internalName.equals("java/lang/Exception")
                || internalName.equals("java/lang/RuntimeException")
                || internalName.endsWith("Exception")
                || internalName.endsWith("Error");
    }
}
