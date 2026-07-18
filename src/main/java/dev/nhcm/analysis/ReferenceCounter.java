package dev.nhcm.analysis;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import org.objectweb.asm.Handle;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;

import java.util.LinkedHashMap;
import java.util.Map;

public final class ReferenceCounter implements Opcodes {
    private ReferenceCounter() {
    }

    public static Usage scan(TransformContext context) {
        Usage usage = new Usage();
        for (JarClass jarClass : context.classes()) {
            for (MethodNode method : jarClass.node().methods) {
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (insn instanceof FieldInsnNode field) {
                        String key = fieldKey(field.owner, field.name, field.desc);
                        if (field.getOpcode() == GETSTATIC || field.getOpcode() == GETFIELD) {
                            usage.fieldReads.merge(key, 1, Integer::sum);
                        } else {
                            usage.fieldWrites.merge(key, 1, Integer::sum);
                        }
                    } else if (insn instanceof MethodInsnNode call) {
                        usage.methodCalls.merge(methodKey(call.owner, call.name, call.desc), 1, Integer::sum);
                    } else if (insn instanceof InvokeDynamicInsnNode indy) {
                        countHandle(usage, indy.bsm);
                        for (Object arg : indy.bsmArgs) {
                            if (arg instanceof Handle handle) {
                                countHandle(usage, handle);
                            } else if (arg instanceof Type type && type.getSort() == Type.METHOD) {
                                usage.methodDescriptors.merge(type.getDescriptor(), 1, Integer::sum);
                            }
                        }
                    } else if (insn instanceof LdcInsnNode ldc) {
                        if (ldc.cst instanceof Handle handle) {
                            countHandle(usage, handle);
                        } else if (ldc.cst instanceof Type type && type.getSort() == Type.METHOD) {
                            usage.methodDescriptors.merge(type.getDescriptor(), 1, Integer::sum);
                        }
                    }
                }
            }
        }
        return usage;
    }

    private static void countHandle(Usage usage, Handle handle) {
        switch (handle.getTag()) {
            case H_GETFIELD, H_GETSTATIC -> usage.fieldReads.merge(fieldKey(handle.getOwner(), handle.getName(), handle.getDesc()), 1, Integer::sum);
            case H_PUTFIELD, H_PUTSTATIC -> usage.fieldWrites.merge(fieldKey(handle.getOwner(), handle.getName(), handle.getDesc()), 1, Integer::sum);
            default -> usage.methodCalls.merge(methodKey(handle.getOwner(), handle.getName(), handle.getDesc()), 1, Integer::sum);
        }
    }

    public static String fieldKey(String owner, String name, String desc) {
        return owner + "." + name + ":" + desc;
    }

    public static String methodKey(String owner, String name, String desc) {
        return owner + "." + name + desc;
    }

    public static final class Usage {
        private final Map<String, Integer> fieldReads = new LinkedHashMap<>();
        private final Map<String, Integer> fieldWrites = new LinkedHashMap<>();
        private final Map<String, Integer> methodCalls = new LinkedHashMap<>();
        private final Map<String, Integer> methodDescriptors = new LinkedHashMap<>();

        public int fieldReads(String owner, String name, String desc) {
            return fieldReads.getOrDefault(fieldKey(owner, name, desc), 0);
        }

        public int fieldWrites(String owner, String name, String desc) {
            return fieldWrites.getOrDefault(fieldKey(owner, name, desc), 0);
        }

        public int methodCalls(String owner, String name, String desc) {
            return methodCalls.getOrDefault(methodKey(owner, name, desc), 0);
        }

        public Map<String, Integer> fieldReads() {
            return fieldReads;
        }

        public Map<String, Integer> fieldWrites() {
            return fieldWrites;
        }

        public Map<String, Integer> methodCalls() {
            return methodCalls;
        }
    }
}
