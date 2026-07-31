package dev.nhcm.analysis;

import org.objectweb.asm.ClassWriter;
import org.objectweb.asm.ConstantDynamic;
import org.objectweb.asm.Handle;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.MultiANewArrayInsnNode;
import org.objectweb.asm.tree.TypeInsnNode;

import java.lang.reflect.Array;
import java.lang.reflect.Field;
import java.util.LinkedHashMap;
import java.util.Map;

/**
 * Evaluates a narrowly whitelisted ZKM DES initializer in an isolated class.
 *
 * <p>The evaluator deliberately accepts only JDK crypto/string operations and
 * writes to private state owned by the class being evaluated. It is not a
 * general-purpose class initializer executor.</p>
 */
public final class PureStaticArrayEvaluator implements Opcodes {
    private static final int MAX_INSTRUCTIONS = 10_000;
    private static final int MAX_OUTPUT_ELEMENTS = 100_000;

    public Outcome evaluate(ClassNode owner, MethodNode clinit) {
        PolicyResult policy = inspect(owner, clinit);
        if (policy.status != Status.SUCCESS) {
            return new Outcome(policy.status, Map.of(), policy.reason);
        }

        try {
            byte[] bytes = sanitizedClassBytes(owner, clinit, policy.fields);
            IsolatedClassLoader loader = new IsolatedClassLoader(
                    owner.name.replace('/', '.'), bytes);
            Class<?> evaluated = Class.forName(
                    owner.name.replace('/', '.'), true, loader);

            Map<FieldKey, Object> values = new LinkedHashMap<>();
            int outputElements = 0;
            for (FieldNode fieldNode : policy.fields.values()) {
                Field field = evaluated.getDeclaredField(fieldNode.name);
                field.setAccessible(true);
                Object value = field.get(null);
                if (value == null || !value.getClass().isArray()
                        || !value.getClass().getComponentType().isPrimitive()) {
                    return Outcome.failed("initializer produced a non-primitive or null array");
                }
                outputElements += Array.getLength(value);
                if (outputElements > MAX_OUTPUT_ELEMENTS) {
                    return Outcome.failed("initializer output exceeds the element limit");
                }
                values.put(new FieldKey(fieldNode.name, fieldNode.desc), cloneArray(value));
            }
            return Outcome.success(values);
        } catch (Throwable throwable) {
            return Outcome.failed(rootCauseName(throwable));
        }
    }

    private static PolicyResult inspect(ClassNode owner, MethodNode clinit) {
        AbstractInsnNode[] instructions = clinit.instructions.toArray();
        if (instructions.length == 0 || instructions.length > MAX_INSTRUCTIONS) {
            return PolicyResult.notCandidate("initializer size is outside the evaluation limit");
        }
        if (!hasDesMarker(instructions)) {
            return PolicyResult.notCandidate("no ZKM DES marker");
        }

        boolean cipherFactory = false;
        boolean cipherDecrypt = false;
        int returns = 0;
        Map<String, FieldNode> outputFields = new LinkedHashMap<>();
        Map<String, Integer> writes = new LinkedHashMap<>();

        for (AbstractInsnNode insn : instructions) {
            if (insn instanceof LdcInsnNode ldc) {
                if (ldc.cst instanceof Handle
                        || ldc.cst instanceof Type
                        || ldc.cst instanceof ConstantDynamic) {
                    return PolicyResult.rejected("dynamic or type constants are not allowed");
                }
            }
            if (insn instanceof InvokeDynamicInsnNode
                    || insn instanceof MultiANewArrayInsnNode) {
                return PolicyResult.rejected("dynamic invocation or multidimensional arrays are not allowed");
            }
            if (insn instanceof MethodInsnNode call) {
                if (!isAllowedCall(call)) {
                    return PolicyResult.rejected("call outside the pure DES policy: "
                            + call.owner + "." + call.name + call.desc);
                }
                cipherFactory |= call.owner.equals("javax/crypto/Cipher")
                        && call.name.equals("getInstance");
                cipherDecrypt |= call.owner.equals("javax/crypto/Cipher")
                        && call.name.equals("doFinal");
            }
            if (insn instanceof FieldInsnNode field) {
                if (field.getOpcode() != PUTSTATIC || !field.owner.equals(owner.name)) {
                    return PolicyResult.rejected("field read or external field write is not allowed");
                }
                FieldNode declaration = findField(owner, field.name, field.desc);
                if (declaration == null
                        || (declaration.access & (ACC_STATIC | ACC_FINAL))
                        != (ACC_STATIC | ACC_FINAL)
                        || !isPrimitiveArray(field.desc)) {
                    return PolicyResult.rejected("initializer writes a non-final primitive-array field");
                }
                outputFields.put(field.name + ":" + field.desc, declaration);
                writes.merge(field.name + ":" + field.desc, 1, Integer::sum);
            }
            if (insn instanceof TypeInsnNode type
                    && !isAllowedTypeInstruction(type)) {
                return PolicyResult.rejected("type operation outside the pure DES policy: " + type.desc);
            }

            int opcode = insn.getOpcode();
            if (opcode == RETURN) {
                returns++;
            } else if (opcode == ATHROW
                    || opcode == JSR
                    || opcode == RET
                    || opcode == GETFIELD
                    || opcode == PUTFIELD
                    || opcode == GETSTATIC
                    || opcode == MONITORENTER
                    || opcode == MONITOREXIT) {
                return PolicyResult.rejected("side-effecting or legacy opcode is not allowed: " + opcode);
            }
        }

        AbstractInsnNode last = lastReal(clinit);
        if (!cipherFactory || !cipherDecrypt) {
            return PolicyResult.rejected("incomplete DES decrypt template");
        }
        if (returns != 1 || last == null || last.getOpcode() != RETURN) {
            return PolicyResult.rejected("initializer must have one terminal return");
        }
        if (!clinit.tryCatchBlocks.isEmpty()) {
            return PolicyResult.rejected("initializer contains exception handlers");
        }
        if (outputFields.isEmpty()) {
            return PolicyResult.rejected("initializer does not write a primitive-array field");
        }
        for (Map.Entry<String, Integer> write : writes.entrySet()) {
            if (write.getValue() != 1) {
                return PolicyResult.rejected("initializer writes an output field more than once");
            }
        }
        return PolicyResult.success(outputFields);
    }

    private static boolean hasDesMarker(AbstractInsnNode[] instructions) {
        for (AbstractInsnNode insn : instructions) {
            if (insn instanceof LdcInsnNode ldc
                    && "DES/CBC/NoPadding".equals(ldc.cst)) {
                return true;
            }
        }
        return false;
    }

    private static boolean isAllowedCall(MethodInsnNode call) {
        String key = call.owner + "." + call.name + call.desc;
        return switch (key) {
            case "javax/crypto/Cipher.getInstance(Ljava/lang/String;)Ljavax/crypto/Cipher;",
                 "javax/crypto/Cipher.init(ILjava/security/Key;Ljava/security/spec/AlgorithmParameterSpec;)V",
                 "javax/crypto/Cipher.doFinal([B)[B",
                 "javax/crypto/SecretKeyFactory.getInstance(Ljava/lang/String;)Ljavax/crypto/SecretKeyFactory;",
                 "javax/crypto/SecretKeyFactory.generateSecret(Ljava/security/spec/KeySpec;)Ljavax/crypto/SecretKey;",
                 "javax/crypto/spec/DESKeySpec.<init>([B)V",
                 "javax/crypto/spec/IvParameterSpec.<init>([B)V",
                 "java/lang/String.length()I",
                 "java/lang/String.substring(II)Ljava/lang/String;",
                 "java/lang/String.getBytes(Ljava/lang/String;)[B" -> true;
            default -> false;
        };
    }

    private static boolean isAllowedTypeInstruction(TypeInsnNode type) {
        if (type.getOpcode() != NEW) {
            return false;
        }
        return type.desc.equals("javax/crypto/spec/DESKeySpec")
                || type.desc.equals("javax/crypto/spec/IvParameterSpec");
    }

    private static FieldNode findField(ClassNode owner, String name, String desc) {
        for (FieldNode field : owner.fields) {
            if (field.name.equals(name) && field.desc.equals(desc)) {
                return field;
            }
        }
        return null;
    }

    private static boolean isPrimitiveArray(String desc) {
        return desc.length() == 2
                && desc.charAt(0) == '['
                && "ZBCSIFJD".indexOf(desc.charAt(1)) >= 0;
    }

    private static AbstractInsnNode lastReal(MethodNode method) {
        AbstractInsnNode cursor = method.instructions.getLast();
        while (cursor != null && cursor.getOpcode() < 0) {
            cursor = cursor.getPrevious();
        }
        return cursor;
    }

    private static byte[] sanitizedClassBytes(ClassNode original,
                                              MethodNode clinit,
                                              Map<String, FieldNode> fields) {
        ClassNode sanitized = new ClassNode();
        sanitized.version = original.version;
        sanitized.access = ACC_PUBLIC | ACC_SUPER;
        sanitized.name = original.name;
        sanitized.superName = "java/lang/Object";

        for (FieldNode field : fields.values()) {
            sanitized.fields.add(new FieldNode(
                    field.access, field.name, field.desc, null, null));
        }

        MethodNode copiedClinit = new MethodNode(
                ASM9, clinit.access, clinit.name, clinit.desc,
                null, null);
        clinit.accept(copiedClinit);
        sanitized.methods.add(copiedClinit);

        ClassWriter writer = new ClassWriter(
                ClassWriter.COMPUTE_FRAMES | ClassWriter.COMPUTE_MAXS);
        sanitized.accept(writer);
        return writer.toByteArray();
    }

    private static Object cloneArray(Object value) {
        int length = Array.getLength(value);
        Object copy = Array.newInstance(value.getClass().getComponentType(), length);
        System.arraycopy(value, 0, copy, 0, length);
        return copy;
    }

    private static String rootCauseName(Throwable throwable) {
        Throwable cursor = throwable;
        while (cursor.getCause() != null && cursor.getCause() != cursor) {
            cursor = cursor.getCause();
        }
        String message = cursor.getMessage();
        return cursor.getClass().getSimpleName()
                + (message == null || message.isBlank() ? "" : ": " + message);
    }

    public enum Status {
        NOT_CANDIDATE,
        REJECTED,
        SUCCESS,
        FAILED
    }

    public record FieldKey(String name, String desc) {
    }

    public record Outcome(Status status, Map<FieldKey, Object> values, String reason) {
        static Outcome success(Map<FieldKey, Object> values) {
            return new Outcome(Status.SUCCESS, Map.copyOf(values), "");
        }

        static Outcome failed(String reason) {
            return new Outcome(Status.FAILED, Map.of(), reason);
        }
    }

    private record PolicyResult(Status status,
                                Map<String, FieldNode> fields,
                                String reason) {
        static PolicyResult notCandidate(String reason) {
            return new PolicyResult(Status.NOT_CANDIDATE, Map.of(), reason);
        }

        static PolicyResult rejected(String reason) {
            return new PolicyResult(Status.REJECTED, Map.of(), reason);
        }

        static PolicyResult success(Map<String, FieldNode> fields) {
            return new PolicyResult(Status.SUCCESS, Map.copyOf(fields), "");
        }
    }

    private static final class IsolatedClassLoader extends ClassLoader {
        private final String targetName;
        private final byte[] targetBytes;

        IsolatedClassLoader(String targetName, byte[] targetBytes) {
            super(PureStaticArrayEvaluator.class.getClassLoader());
            this.targetName = targetName;
            this.targetBytes = targetBytes;
        }

        @Override
        protected Class<?> loadClass(String name, boolean resolve)
                throws ClassNotFoundException {
            synchronized (getClassLoadingLock(name)) {
                if (!name.equals(targetName)) {
                    return super.loadClass(name, resolve);
                }
                Class<?> loaded = findLoadedClass(name);
                if (loaded == null) {
                    loaded = defineClass(name, targetBytes, 0, targetBytes.length);
                }
                if (resolve) {
                    resolveClass(loaded);
                }
                return loaded;
            }
        }
    }
}
