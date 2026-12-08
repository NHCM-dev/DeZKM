package dev.nhcm.analysis;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import org.objectweb.asm.ConstantDynamic;
import org.objectweb.asm.Handle;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;

import java.util.LinkedHashMap;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;

public final class ReferenceCounter implements Opcodes {
    private ReferenceCounter() {
    }

    public static Usage scan(TransformContext context) {
        Usage usage = new Usage(context);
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
                        if (field.getOpcode() == GETSTATIC || field.getOpcode() == PUTSTATIC) {
                            usage.countInherited(field.owner, field.name, field.desc, true,
                                    field.getOpcode() == GETSTATIC ? usage.fieldReads : usage.fieldWrites);
                        }
                    } else if (insn instanceof MethodInsnNode call) {
                        usage.methodCalls.merge(methodKey(call.owner, call.name, call.desc), 1, Integer::sum);
                        if (call.getOpcode() == INVOKESTATIC) {
                            usage.countInherited(call.owner, call.name, call.desc, false, usage.methodCalls);
                        }
                    } else if (insn instanceof InvokeDynamicInsnNode indy) {
                        countHandle(usage, indy.bsm);
                        for (Object arg : indy.bsmArgs) {
                            countConstant(usage, arg);
                        }
                    } else if (insn instanceof LdcInsnNode ldc) {
                        countConstant(usage, ldc.cst);
                    }
                }
            }
        }
        return usage;
    }

    private static void countConstant(Usage usage, Object value) {
        if (value instanceof Handle handle) {
            countHandle(usage, handle);
        } else if (value instanceof Type type && type.getSort() == Type.METHOD) {
            usage.methodDescriptors.merge(type.getDescriptor(), 1, Integer::sum);
        } else if (value instanceof ConstantDynamic dynamic) {
            countHandle(usage, dynamic.getBootstrapMethod());
            for (int i = 0; i < dynamic.getBootstrapMethodArgumentCount(); i++) {
                countConstant(usage, dynamic.getBootstrapMethodArgument(i));
            }
        }
    }

    private static void countHandle(Usage usage, Handle handle) {
        String owner = handle.getOwner();
        String name = handle.getName();
        String desc = handle.getDesc();
        switch (handle.getTag()) {
            case H_GETFIELD, H_GETSTATIC -> usage.fieldReads.merge(fieldKey(owner, name, desc), 1, Integer::sum);
            case H_PUTFIELD, H_PUTSTATIC -> usage.fieldWrites.merge(fieldKey(owner, name, desc), 1, Integer::sum);
            default -> usage.methodCalls.merge(methodKey(owner, name, desc), 1, Integer::sum);
        }
        switch (handle.getTag()) {
            case H_GETSTATIC -> usage.countInherited(owner, name, desc, true, usage.fieldReads);
            case H_PUTSTATIC -> usage.countInherited(owner, name, desc, true, usage.fieldWrites);
            case H_INVOKESTATIC -> usage.countInherited(owner, name, desc, false, usage.methodCalls);
            default -> {
            }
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
        private final Map<String, String> declarationOwners = new HashMap<>();
        private final TransformContext context;

        private Usage(TransformContext context) {
            this.context = context;
        }

        private void countInherited(String owner, String name, String desc, boolean field,
                                    Map<String, Integer> references) {
            if (!context.classMap().containsKey(owner)) {
                return;
            }
            String key = field ? fieldKey(owner, name, desc) : methodKey(owner, name, desc);
            String declaration = declarationOwners.computeIfAbsent(key,
                    ignored -> declaringOwner(owner, name, desc, field, new HashSet<>()));
            if (!declaration.isEmpty() && !declaration.equals(owner)) {
                references.merge(field ? fieldKey(declaration, name, desc) : methodKey(declaration, name, desc),
                        1, Integer::sum);
            }
        }

        private String declaringOwner(String owner, String name, String desc, boolean field, Set<String> seen) {
            if (!seen.add(owner)) {
                return "";
            }
            ClassNode node = context.findClass(owner).orElse(null);
            if (node == null) {
                return "";
            }
            if (field) {
                if (node.fields.stream().anyMatch(member -> member.name.equals(name) && member.desc.equals(desc))) {
                    return owner;
                }
                for (String iface : node.interfaces) {
                    String inherited = declaringOwner(iface, name, desc, true, seen);
                    if (!inherited.isEmpty()) {
                        return inherited;
                    }
                }
            } else if (node.methods.stream().anyMatch(member -> member.name.equals(name) && member.desc.equals(desc))) {
                return owner;
            }
            return node.superName == null ? "" : declaringOwner(node.superName, name, desc, field, seen);
        }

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
