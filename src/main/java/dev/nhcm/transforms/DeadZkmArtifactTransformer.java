package dev.nhcm.transforms;

import dev.nhcm.analysis.ReferenceCounter;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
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
                    if (fieldNode == null || !isPrivateStaticArtifactField(fieldNode)) {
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
                if (!isPrivateStatic(method) || method.name.equals("<clinit>") || method.name.equals("<init>")) {
                    continue;
                }
                if (usage.methodCalls(jarClass.node().name, method.name, method.desc) != 0 || !isZkmArtifactMethod(method)) {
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
                    if (fieldNode == null || !isPrivateStaticArtifactField(fieldNode)) {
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
                if (!isPrivateStaticArtifactField(field)) {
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

    private static boolean isPrivateStaticArtifactField(FieldNode field) {
        if ((field.access & ACC_PRIVATE) == 0 || (field.access & ACC_STATIC) == 0) {
            return false;
        }
        if (field.desc.startsWith("[")) {
            return true;
        }
        return field.desc.equals("Ljava/util/Map;")
                || field.desc.equals("Ljava/util/HashMap;")
                || field.desc.equals("Ljava/util/concurrent/ConcurrentHashMap;")
                || field.desc.equals("Ljavax/crypto/Cipher;")
                || field.desc.equals("Ljavax/crypto/SecretKeyFactory;")
                || field.desc.equals("Ljavax/crypto/spec/IvParameterSpec;");
    }

    private static boolean isZkmArtifactMethod(MethodNode method) {
        String desc = method.desc;
        if (desc.equals("(IJ)Ljava/lang/String;")
                || desc.equals("(II)Ljava/lang/String;")
                || desc.equals("(IJ)I")
                || desc.equals("(IJ)Z")
                || desc.equals("(IJ)B")
                || desc.equals("(IJ)C")
                || desc.equals("(IJ)S")
                || desc.equals("(IJ)J")
                || desc.equals("(IJ)F")
                || desc.equals("(IJ)D")
                || desc.equals("(JJ)I")
                || desc.equals("(JJ)Ljava/lang/Class;")
                || desc.equals("(JJ)Ljava/lang/reflect/Field;")
                || desc.equals("(JJ)Ljava/lang/reflect/Method;")
                || desc.equals("(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/String;Ljava/lang/invoke/MethodType;)Ljava/lang/invoke/CallSite;")
                || desc.equals("(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/invoke/MutableCallSite;Ljava/lang/String;Ljava/lang/invoke/MethodType;[Ljava/lang/Object;)Ljava/lang/Object;")
                || desc.equals("(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/invoke/MutableCallSite;Ljava/lang/String;Ljava/lang/invoke/MethodType;JJ)Ljava/lang/invoke/MethodHandle;")) {
            return true;
        }
        if (isExceptionPassthrough(method)) {
            return true;
        }

        boolean hasCrypto = false;
        boolean hasMethodHandles = false;
        boolean hasReflection = false;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof LdcInsnNode ldc && ldc.cst instanceof String value) {
                if (value.startsWith("DES/CBC/")) {
                    hasCrypto = true;
                }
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
        return hasCrypto || hasMethodHandles || hasReflection;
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
