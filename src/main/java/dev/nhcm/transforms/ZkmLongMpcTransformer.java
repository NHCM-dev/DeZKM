package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;

import java.lang.reflect.Method;
import java.lang.reflect.Field;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;

public final class ZkmLongMpcTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-long-mpc";
    }

    @Override
    public int transform(TransformContext context) {
        if (!context.options().executeLongDecrypters) {
            context.note("Skipped long MPC decrypter execution because --no-execute was used.");
            return 0;
        }

        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            MethodNode clinit = findClinit(jarClass);
            if (clinit == null || context.isMethodExcluded(jarClass.node(), clinit)) {
                continue;
            }
            changes += decryptInClinit(context, jarClass, clinit);
        }
        return changes;
    }

    private int decryptInClinit(TransformContext context, JarClass jarClass, MethodNode clinit) {
        int changes = 0;
        List<AbstractInsnNode> insns = AsmHelper.realInstructions(clinit);
        Map<FieldInsnNode, Pattern> patterns = new HashMap<>();
        for (int i = 0; i + 7 < insns.size(); i++) {
            Optional<Long> key1 = AsmHelper.longValue(insns.get(i));
            Optional<Long> key2 = AsmHelper.longValue(insns.get(i + 1));
            if (key1.isEmpty() || key2.isEmpty()) {
                continue;
            }

            if (!isInvokeStatic(insns.get(i + 2), "java/lang/invoke/MethodHandles", "lookup", "()Ljava/lang/invoke/MethodHandles$Lookup;")) {
                continue;
            }
            if (!isInvokeVirtual(insns.get(i + 3), "java/lang/invoke/MethodHandles$Lookup", "lookupClass", "()Ljava/lang/Class;")) {
                continue;
            }
            if (!(insns.get(i + 4) instanceof MethodInsnNode create) || create.getOpcode() != INVOKESTATIC) {
                continue;
            }
            if (!create.desc.startsWith("(JJLjava/lang/Object;)L")) {
                continue;
            }
            Optional<Long> decryptKey = AsmHelper.longValue(insns.get(i + 5));
            if (decryptKey.isEmpty()) {
                continue;
            }
            if (!(insns.get(i + 6) instanceof MethodInsnNode decrypt) || decrypt.getOpcode() != INVOKEINTERFACE || !decrypt.desc.equals("(J)J")) {
                continue;
            }
            if (!(insns.get(i + 7) instanceof FieldInsnNode put) || put.getOpcode() != PUTSTATIC || !put.desc.equals("J")) {
                continue;
            }
            if (context.isFieldExcluded(put.owner, put.name, put.desc)) {
                continue;
            }

            patterns.put(put, new Pattern(insns.get(i), insns.get(i + 6), create, decrypt, key1.get(), key2.get(), decryptKey.get(), put));
        }

        if (patterns.isEmpty()) {
            return 0;
        }

        Map<String, Long> initializedValues = readInitializedLongFields(context, jarClass, patterns);
        for (Pattern pattern : patterns.values()) {
            Long value = initializedValues.get(fieldKey(pattern.put));
            if (value == null) {
                try {
                    value = invokeLongDecrypter(new IsolatedJarLoader(context.originalClassBytes()), jarClass, pattern.create, pattern.decrypt,
                            pattern.key1, pattern.key2, pattern.decryptKey);
                } catch (Throwable throwable) {
                    context.note("Long MPC decrypt failed in " + jarClass.node().name + "." + putName(pattern.put) + ": " + throwable.getClass().getSimpleName());
                    continue;
                }
            }

            try {
                context.knownValues().putStatic(pattern.put.owner, pattern.put.name, pattern.put.desc, value);

                InsnList replacement = new InsnList();
                replacement.add(new LdcInsnNode(value));
                clinit.instructions.insertBefore(pattern.first, replacement);
                AsmHelper.removeInclusive(clinit.instructions, pattern.first, pattern.lastBeforePut);
                changes++;
            } catch (Throwable throwable) {
                context.note("Long MPC patch failed in " + jarClass.node().name + "." + putName(pattern.put) + ": " + throwable.getClass().getSimpleName());
            }
        }
        return changes;
    }

    private Map<String, Long> readInitializedLongFields(TransformContext context, JarClass jarClass, Map<FieldInsnNode, Pattern> patterns) {
        Map<String, Long> values = new HashMap<>();
        try {
            IsolatedJarLoader runtimeLoader = new IsolatedJarLoader(context.originalClassBytes());
            Class<?> clazz = Class.forName(jarClass.node().name.replace('/', '.'), true, runtimeLoader);
            for (Pattern pattern : patterns.values()) {
                if (!pattern.put.owner.equals(jarClass.node().name)) {
                    continue;
                }
                Field field = clazz.getDeclaredField(pattern.put.name);
                field.setAccessible(true);
                values.put(fieldKey(pattern.put), field.getLong(null));
            }
        } catch (Throwable ignored) {
            values.clear();
        }
        return values;
    }

    private static String putName(FieldInsnNode put) {
        return put.name + put.desc;
    }

    private static String fieldKey(FieldInsnNode put) {
        return put.owner + "." + put.name + ":" + put.desc;
    }

    private long invokeLongDecrypter(IsolatedJarLoader loader,
                                    JarClass lookupJarClass,
                                    MethodInsnNode create,
                                    MethodInsnNode decrypt,
                                    long key1,
                                    long key2,
                                    long decryptKey) throws Exception {
        Class<?> owner = Class.forName(create.owner.replace('/', '.'), true, loader);
        Object lookupObject = lookupObject(loader, lookupJarClass.node().name);
        Method createMethod = owner.getDeclaredMethod(create.name, long.class, long.class, Object.class);
        createMethod.setAccessible(true);
        Object decrypter = createMethod.invoke(null, key1, key2, lookupObject);
        Method decryptMethod = decrypter.getClass().getMethod(decrypt.name, long.class);
        decryptMethod.setAccessible(true);
        return (Long) decryptMethod.invoke(decrypter, decryptKey);
    }

    private static Object lookupObject(IsolatedJarLoader loader, String internalName) {
        try {
            return Class.forName(internalName.replace('/', '.'), false, loader);
        } catch (Throwable ignored) {
            return internalName;
        }
    }

    private static MethodNode findClinit(JarClass jarClass) {
        for (MethodNode method : jarClass.node().methods) {
            if (method.name.equals("<clinit>") && method.desc.equals("()V")) {
                return method;
            }
        }
        return null;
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

    private record Pattern(AbstractInsnNode first,
                           AbstractInsnNode lastBeforePut,
                           MethodInsnNode create,
                           MethodInsnNode decrypt,
                           long key1,
                           long key2,
                           long decryptKey,
                           FieldInsnNode put) {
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
            if (bytes == null) {
                throw new ClassNotFoundException(name);
            }
            return defineClass(name, bytes, 0, bytes.length);
        }
    }
}
