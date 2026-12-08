package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.eval.MpcInterpreter;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.ClassWriter;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.lang.reflect.Field;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.OptionalLong;
import java.util.Set;

/**
 * Interprets ZKM MPC long keys and can fall back to isolated JVM evaluation
 * for helpers outside the interpreter's model.
 * The factory behind these initializers is stateful. Each target therefore gets
 * a fresh loader, while that target and its parents share the loader and follow
 * normal JVM parent-first initialization. This preserves superclass state without
 * leaking factory state between unrelated class initialization chains.
 */
public final class ZkmLongMpcTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-long-mpc";
    }

    @Override
    public int transform(TransformContext context) {
        Map<String, TargetClass> targets = collectTargets(context);
        if (targets.isEmpty()) {
            return 0;
        }

        Map<String, Long> values = new LinkedHashMap<>();
        List<TargetClass> unresolved = new ArrayList<>();
        Set<String> failures = new LinkedHashSet<>();
        MpcInterpreter interpreter = new MpcInterpreter(context);
        for (TargetClass target : targets.values()) {
            interpreter.reset();
            Map<String, Long> localValues = new LinkedHashMap<>();
            if (interpretHierarchy(context, targets, target.owner, interpreter, localValues, new HashSet<>())) {
                context.markMpcHelperClasses(interpreter.visitedHelpers());
                for (Pattern pattern : target.patterns) {
                    values.put(pattern.valueKey, localValues.get(pattern.valueKey));
                }
            } else {
                unresolved.add(target);
                if (failures.size() < 8) {
                    failures.add(interpreter.failure());
                }
            }
        }
        int interpretedClasses = targets.size() - unresolved.size();
        if (!unresolved.isEmpty() && context.options().verbose) {
            context.note("ZKM long MPC static evaluation could not resolve " + unresolved.size()
                    + " target hierarchies: " + String.join(", ", failures) + ".");
        }
        int initializedClasses = 0;
        if (!unresolved.isEmpty() && context.options().executeIsolatedCode) {
            initializedClasses = evaluateOnJvm(context, targets, unresolved, values);
        }

        int changes = 0;
        int fieldChanges = 0;
        int localChanges = 0;
        for (TargetClass target : targets.values()) {
            for (Pattern pattern : target.patterns) {
                Long value = values.get(pattern.valueKey);
                if (value == null) {
                    continue;
                }
                if (pattern.put != null) {
                    context.knownValues().putStatic(pattern.put.owner, pattern.put.name, pattern.put.desc, value);
                    context.markMpcKeyField(pattern.put.owner, pattern.put.name, pattern.put.desc);
                    fieldChanges++;
                } else {
                    localChanges++;
                }
                InsnList replacement = new InsnList();
                replacement.add(new LdcInsnNode(value));
                target.clinit.instructions.insertBefore(pattern.first, replacement);
                AsmHelper.removeInclusive(target.clinit.instructions, pattern.first, pattern.lastBeforeSink);
                changes++;
            }
        }

        if (context.options().verbose && changes > 0) {
            context.note("ZKM long MPC: restored " + fieldChanges + " fields and "
                    + localChanges + " local keys (static target hierarchies=" + interpretedClasses
                    + ", JVM target hierarchies=" + initializedClasses + ").");
        }
        return changes;
    }

    private static boolean interpretHierarchy(TransformContext context, Map<String, TargetClass> targets,
                                              String owner, MpcInterpreter interpreter,
                                              Map<String, Long> values, Set<String> seen) {
        ClassNode node = context.findClass(owner).orElse(null);
        if (node == null) {
            return true;
        }
        if (seen.size() >= 64 || !seen.add(owner)) {
            return false;
        }
        if (node.superName != null && !interpretHierarchy(context, targets, node.superName, interpreter, values, seen)) {
            return false;
        }
        TargetClass target = targets.get(owner);
        if (target != null) {
            for (Pattern pattern : target.patterns) {
                Type lookupClass = switch (pattern.contextArgument.kind) {
                    case LOOKUP_CLASS -> Type.getObjectType(owner);
                    case CLASS_LITERAL -> pattern.contextArgument.classLiteral;
                    case NULL -> null;
                };
                OptionalLong result = interpreter.decrypt(pattern.create, pattern.decrypt,
                        pattern.key1, pattern.key2, lookupClass, pattern.decryptKey);
                if (result.isEmpty()) {
                    return false;
                }
                long value = result.getAsLong();
                values.put(pattern.valueKey, pattern.postXor == null ? value : value ^ pattern.postXor);
            }
        }
        return true;
    }

    private static int evaluateOnJvm(TransformContext context, Map<String, TargetClass> targets,
                                     List<TargetClass> unresolved, Map<String, Long> values) {
        Map<String, byte[]> isolatedBytes = new HashMap<>(context.originalClassBytes());
        for (String owner : collectSanitizedHierarchy(context, targets.keySet())) {
            context.findClass(owner).ifPresent(node -> isolatedBytes.put(owner, sanitizedClassBytes(
                    node, targets.containsKey(owner) ? targets.get(owner).patterns : List.of())));
        }

        int initialized = 0;
        for (TargetClass target : unresolved) {
            Map<String, Long> localValues = new LinkedHashMap<>();
            try {
                IsolatedJarLoader loader = new IsolatedJarLoader(isolatedBytes);
                Class<?> runtimeClass = Class.forName(target.owner.replace('/', '.'), true, loader);
                for (Pattern pattern : target.patterns) {
                    Field field = runtimeClass.getDeclaredField(pattern.runtimeFieldName);
                    field.setAccessible(true);
                    localValues.put(pattern.valueKey, field.getLong(null));
                }
                values.putAll(localValues);
                initialized++;
            } catch (Throwable throwable) {
                context.note("Long MPC hierarchy execution failed for " + target.owner + ": "
                        + rootCauseName(throwable) + "; kept its original initializer.");
            }
        }
        return initialized;
    }

    private static Map<String, TargetClass> collectTargets(TransformContext context) {
        Map<String, TargetClass> result = new LinkedHashMap<>();
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            MethodNode clinit = findClinit(jarClass.node());
            if (clinit == null || context.isMethodExcluded(jarClass.node(), clinit)) {
                continue;
            }
            List<Pattern> patterns = findPatterns(context, jarClass.node(), clinit);
            if (!patterns.isEmpty()) {
                result.put(jarClass.node().name, new TargetClass(jarClass.node().name, clinit, patterns));
            }
        }
        return result;
    }

    private static List<Pattern> findPatterns(TransformContext context, ClassNode owner, MethodNode clinit) {
        List<Pattern> patterns = new ArrayList<>();
        List<AbstractInsnNode> insns = AsmHelper.realInstructions(clinit);
        for (int i = 0; i + 6 < insns.size(); i++) {
            Optional<Long> key1 = AsmHelper.longValue(insns.get(i));
            Optional<Long> key2 = AsmHelper.longValue(insns.get(i + 1));
            if (key1.isEmpty() || key2.isEmpty()) {
                continue;
            }

            ContextArgument contextArgument;
            int createIndex;
            if (i + 7 < insns.size()
                    && isInvokeStatic(insns.get(i + 2), "java/lang/invoke/MethodHandles", "lookup",
                    "()Ljava/lang/invoke/MethodHandles$Lookup;")
                    && isInvokeVirtual(insns.get(i + 3), "java/lang/invoke/MethodHandles$Lookup", "lookupClass",
                    "()Ljava/lang/Class;")) {
                contextArgument = new ContextArgument(ContextKind.LOOKUP_CLASS, null);
                createIndex = i + 4;
            } else if (insns.get(i + 2).getOpcode() == ACONST_NULL) {
                contextArgument = new ContextArgument(ContextKind.NULL, null);
                createIndex = i + 3;
            } else if (insns.get(i + 2) instanceof LdcInsnNode ldc && ldc.cst instanceof Type type) {
                contextArgument = new ContextArgument(ContextKind.CLASS_LITERAL, type);
                createIndex = i + 3;
            } else {
                continue;
            }

            if (createIndex + 3 >= insns.size()
                    || !(insns.get(createIndex) instanceof MethodInsnNode create)
                    || create.getOpcode() != INVOKESTATIC
                    || !create.desc.startsWith("(JJLjava/lang/Object;)L")) {
                continue;
            }
            Optional<Long> decryptKey = AsmHelper.longValue(insns.get(createIndex + 1));
            if (decryptKey.isEmpty()
                    || !(insns.get(createIndex + 2) instanceof MethodInsnNode decrypt)
                    || decrypt.getOpcode() != INVOKEINTERFACE
                    || !decrypt.desc.equals("(J)J")) {
                continue;
            }
            AbstractInsnNode lastBeforeSink;
            FieldInsnNode put = null;
            VarInsnNode store = null;
            Long postXor = null;
            AbstractInsnNode sink = insns.get(createIndex + 3);
            if (sink instanceof FieldInsnNode field
                    && field.getOpcode() == PUTSTATIC
                    && field.desc.equals("J")
                    && field.owner.equals(owner.name)
                    && !context.isFieldExcluded(field.owner, field.name, field.desc)) {
                put = field;
                lastBeforeSink = decrypt;
            } else if (sink instanceof VarInsnNode local && local.getOpcode() == LSTORE) {
                store = local;
                lastBeforeSink = decrypt;
            } else if (createIndex + 5 < insns.size()
                    && AsmHelper.longValue(sink).isPresent()
                    && insns.get(createIndex + 4).getOpcode() == LXOR
                    && insns.get(createIndex + 5) instanceof VarInsnNode local
                    && local.getOpcode() == LSTORE) {
                postXor = AsmHelper.longValue(sink).orElseThrow();
                store = local;
                lastBeforeSink = insns.get(createIndex + 4);
            } else {
                continue;
            }
            int patternIndex = patterns.size();
            String runtimeFieldName = put == null ? uniqueRuntimeFieldName(owner, patternIndex) : put.name;
            String valueKey = put == null
                    ? owner.name + "." + clinit.name + clinit.desc + "#mpc-local-" + patternIndex
                    : fieldKey(put);
            patterns.add(new Pattern(insns.get(i), lastBeforeSink, create, decrypt,
                    key1.get(), key2.get(), decryptKey.get(), postXor, put, store,
                    runtimeFieldName, valueKey, contextArgument));
        }
        return patterns;
    }

    private static String uniqueRuntimeFieldName(ClassNode owner, int index) {
        String candidate = "$dezkMpc$" + index;
        Set<String> names = new HashSet<>();
        for (FieldNode field : owner.fields) {
            names.add(field.name);
        }
        while (names.contains(candidate)) {
            candidate += "$";
        }
        return candidate;
    }

    private static Set<String> collectSanitizedHierarchy(TransformContext context, Set<String> targets) {
        Set<String> result = new LinkedHashSet<>();
        for (String target : targets) {
            String cursor = target;
            while (cursor != null && !cursor.equals("java/lang/Object") && result.add(cursor)) {
                Optional<ClassNode> node = context.findClass(cursor);
                if (node.isEmpty()) {
                    break;
                }
                cursor = node.get().superName;
            }
        }
        return result;
    }

    private static byte[] sanitizedClassBytes(ClassNode original, List<Pattern> patterns) {
        ClassNode sanitized = new ClassNode();
        sanitized.version = original.version;
        sanitized.access = original.access & ~(ACC_INTERFACE | ACC_ANNOTATION);
        sanitized.name = original.name;
        sanitized.superName = original.superName == null ? "java/lang/Object" : original.superName;
        sanitized.interfaces = new ArrayList<>();

        for (FieldNode field : original.fields) {
            if ((field.access & ACC_STATIC) != 0 && field.desc.equals("J")) {
                sanitized.fields.add(new FieldNode(field.access, field.name, field.desc, null, field.value));
            }
        }
        for (Pattern pattern : patterns) {
            if (pattern.put == null) {
                sanitized.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC,
                        pattern.runtimeFieldName, "J", null, null));
            }
        }

        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        for (Pattern pattern : patterns) {
            clinit.instructions.add(new LdcInsnNode(pattern.key1));
            clinit.instructions.add(new LdcInsnNode(pattern.key2));
            appendContextArgument(clinit.instructions, pattern.contextArgument);
            clinit.instructions.add(new MethodInsnNode(INVOKESTATIC, pattern.create.owner, pattern.create.name,
                    pattern.create.desc, pattern.create.itf));
            clinit.instructions.add(new LdcInsnNode(pattern.decryptKey));
            clinit.instructions.add(new MethodInsnNode(INVOKEINTERFACE, pattern.decrypt.owner, pattern.decrypt.name,
                    pattern.decrypt.desc, true));
            if (pattern.postXor != null) {
                clinit.instructions.add(new LdcInsnNode(pattern.postXor));
                clinit.instructions.add(new InsnNode(LXOR));
            }
            clinit.instructions.add(new FieldInsnNode(PUTSTATIC, original.name,
                    pattern.runtimeFieldName, "J"));
        }
        clinit.instructions.add(new InsnNode(RETURN));
        sanitized.methods.add(clinit);

        ClassWriter writer = new ClassWriter(ClassWriter.COMPUTE_MAXS);
        sanitized.accept(writer);
        return writer.toByteArray();
    }

    private static void appendContextArgument(InsnList instructions, ContextArgument argument) {
        switch (argument.kind) {
            case LOOKUP_CLASS -> {
                instructions.add(new MethodInsnNode(INVOKESTATIC, "java/lang/invoke/MethodHandles", "lookup",
                        "()Ljava/lang/invoke/MethodHandles$Lookup;", false));
                instructions.add(new MethodInsnNode(INVOKEVIRTUAL, "java/lang/invoke/MethodHandles$Lookup",
                        "lookupClass", "()Ljava/lang/Class;", false));
            }
            case NULL -> instructions.add(new InsnNode(ACONST_NULL));
            case CLASS_LITERAL -> instructions.add(new LdcInsnNode(argument.classLiteral));
        }
    }

    private static byte[] skeletonBytes(String binaryName) {
        String internalName = binaryName.replace('.', '/');
        ClassWriter writer = new ClassWriter(0);
        writer.visit(V1_8, ACC_PUBLIC, internalName, null, "java/lang/Object", null);
        writer.visitEnd();
        return writer.toByteArray();
    }

    private static MethodNode findClinit(ClassNode owner) {
        for (MethodNode method : owner.methods) {
            if (method.name.equals("<clinit>") && method.desc.equals("()V")) {
                return method;
            }
        }
        return null;
    }

    private static String fieldKey(FieldInsnNode put) {
        return put.owner + "." + put.name + ":" + put.desc;
    }

    private static String rootCauseName(Throwable throwable) {
        Throwable cursor = throwable;
        while (cursor.getCause() != null && cursor.getCause() != cursor) {
            cursor = cursor.getCause();
        }
        return cursor.getClass().getSimpleName();
    }

    private static boolean isInvokeStatic(AbstractInsnNode insn, String owner, String name, String desc) {
        return insn instanceof MethodInsnNode method
                && method.getOpcode() == INVOKESTATIC
                && method.owner.equals(owner)
                && method.name.equals(name)
                && method.desc.equals(desc);
    }

    private static boolean isInvokeVirtual(AbstractInsnNode insn, String owner, String name, String desc) {
        return insn instanceof MethodInsnNode method
                && method.getOpcode() == INVOKEVIRTUAL
                && method.owner.equals(owner)
                && method.name.equals(name)
                && method.desc.equals(desc);
    }

    private record TargetClass(String owner, MethodNode clinit, List<Pattern> patterns) {
    }

    private record Pattern(AbstractInsnNode first,
                           AbstractInsnNode lastBeforeSink,
                           MethodInsnNode create,
                           MethodInsnNode decrypt,
                           long key1,
                           long key2,
                           long decryptKey,
                           Long postXor,
                           FieldInsnNode put,
                           VarInsnNode store,
                           String runtimeFieldName,
                           String valueKey,
                           ContextArgument contextArgument) {
    }

    private enum ContextKind {
        LOOKUP_CLASS,
        NULL,
        CLASS_LITERAL
    }

    private record ContextArgument(ContextKind kind, Type classLiteral) {
    }

    private static final class IsolatedJarLoader extends ClassLoader {
        private final Map<String, byte[]> classBytes = new HashMap<>();

        IsolatedJarLoader(Map<String, byte[]> originalClassBytes) {
            super(ZkmLongMpcTransformer.class.getClassLoader());
            originalClassBytes.forEach((name, bytes) -> classBytes.put(name.replace('/', '.'), bytes));
        }

        @Override
        protected Class<?> findClass(String name) throws ClassNotFoundException {
            byte[] bytes = classBytes.get(name);
            if (bytes == null && isSkeletonCandidate(name)) {
                bytes = skeletonBytes(name);
                classBytes.put(name, bytes);
            }
            if (bytes == null) {
                throw new ClassNotFoundException(name);
            }
            return defineClass(name, bytes, 0, bytes.length);
        }

        private static boolean isSkeletonCandidate(String name) {
            return !name.startsWith("java.")
                    && !name.startsWith("javax.")
                    && !name.startsWith("jdk.")
                    && !name.startsWith("sun.");
        }
    }
}
