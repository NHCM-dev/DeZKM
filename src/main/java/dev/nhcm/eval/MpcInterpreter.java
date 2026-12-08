package dev.nhcm.eval;

import dev.nhcm.core.TransformContext;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.OptionalLong;
import java.util.HashSet;
import java.util.Set;

/** Interprets ZKM's stateful MPC helper with a disposable heap and a fixed JDK allowlist. */
public final class MpcInterpreter implements Opcodes {
    private static final int MAX_STEPS = 40_000_000;
    private static final int MAX_ALLOCATIONS = 250_000;
    private static final int MAX_DEPTH = 64;

    private final TransformContext context;
    private final ConstantInterpreter interpreter;
    private final Map<MethodNode, ConstantInterpreter.Code> code = new IdentityHashMap<>();
    private final Map<FieldInsnNode, FieldNode> fieldReferences = new IdentityHashMap<>();
    private final Map<String, Map<String, Object>> staticFields = new HashMap<>();
    private final Map<Type, Type> classLiterals = new HashMap<>();
    private final Set<String> visitedHelpers = new HashSet<>();
    private final MpcPrimitiveCache primitiveCache = new MpcPrimitiveCache();
    private int remainingSteps;
    private int remainingAllocations;
    private int depth;
    private String failure;

    public MpcInterpreter(TransformContext context) {
        this.context = context;
        this.interpreter = new ConstantInterpreter(context, this);
        reset();
    }

    public void reset() {
        staticFields.clear();
        classLiterals.clear();
        visitedHelpers.clear();
        primitiveCache.resetHeap();
        remainingSteps = MAX_STEPS;
        remainingAllocations = MAX_ALLOCATIONS;
        depth = 0;
        failure = null;
    }

    public OptionalLong decrypt(MethodInsnNode factory, MethodInsnNode decryptor,
                                long key1, long key2, Type lookupClass, long key) {
        try {
            Object caller = lookupClass == null ? null : literal(lookupClass);
            Object receiver = invoke(INVOKESTATIC, factory.owner, factory.name, factory.desc,
                    null, new Object[]{key1, key2, caller});
            Object value = invoke(INVOKEINTERFACE, decryptor.owner, decryptor.name, decryptor.desc,
                    receiver, new Object[]{key});
            return value instanceof Long result ? OptionalLong.of(result) : OptionalLong.empty();
        } catch (RuntimeException ignored) {
            return OptionalLong.empty();
        }
    }

    public String failure() {
        return failure == null ? "unsupported operation" : failure;
    }

    public Set<String> visitedHelpers() {
        return Set.copyOf(visitedHelpers);
    }

    ConstantInterpreter.Code code(MethodNode method) {
        return code.computeIfAbsent(method, ConstantInterpreter.Code::new);
    }

    void step() {
        if (--remainingSteps < 0) {
            throw unsupported("instruction budget exceeded");
        }
    }

    void reserve(int size) {
        if (size < 0 || size > remainingAllocations) {
            throw unsupported("allocation budget exceeded");
        }
        remainingAllocations -= size;
    }

    void arrayWritten(Object array) {
        primitiveCache.arrayWritten(array);
    }

    Object literal(Object value) {
        if (value instanceof Type type && type.getSort() != Type.METHOD) {
            return classLiterals.computeIfAbsent(type, ignored -> type);
        }
        if (value instanceof String || value instanceof Number) {
            return value;
        }
        throw unsupported("dynamic constant");
    }

    Object allocate(String type) {
        reserve(1);
        return switch (type) {
            case "java/util/ArrayList", "java/util/Vector" -> new ArrayList<>();
            case "java/util/concurrent/ConcurrentHashMap" -> new HashMap<MapKey, Object>();
            default -> {
                initialize(type);
                yield new Instance(type, new HashMap<>());
            }
        };
    }

    boolean isInstance(String type, Object value) {
        if (value == null) {
            return false;
        }
        if (type.equals("java/lang/Object")) {
            return true;
        }
        if (value instanceof Instance instance) {
            return extendsType(instance.type, type, 0);
        }
        if (value instanceof Type) {
            return type.equals("java/lang/Class");
        }
        if (value.getClass().isArray()) {
            return Type.getDescriptor(value.getClass()).equals(type)
                    || type.equals("java/lang/Cloneable") || type.equals("java/io/Serializable");
        }
        return value instanceof String && type.equals("java/lang/String");
    }

    private boolean extendsType(String candidate, String type, int distance) {
        if (candidate.equals(type)) {
            return true;
        }
        if (candidate.equals("java/lang/Object") || distance >= MAX_DEPTH) {
            return false;
        }
        step();
        ClassNode node = findClass(candidate);
        for (String iface : node.interfaces) {
            if (extendsType(iface, type, distance + 1)) {
                return true;
            }
        }
        return node.superName != null && extendsType(node.superName, type, distance + 1);
    }

    Object readField(FieldInsnNode field, Object receiver) {
        return fieldState(field, receiver).get(fieldKey(field.owner, field.name, field.desc));
    }

    void writeField(FieldInsnNode field, Object receiver, Object value) {
        fieldState(field, receiver).put(fieldKey(field.owner, field.name, field.desc), value);
    }

    private Map<String, Object> fieldState(FieldInsnNode field, Object receiver) {
        FieldNode declaration = fieldReferences.computeIfAbsent(field, this::resolveField);
        if ((declaration.access & ACC_STATIC) != 0) {
            initialize(field.owner);
            return staticFields.get(field.owner);
        }
        if (receiver instanceof Instance instance && isInstance(field.owner, instance)) {
            String key = fieldKey(field.owner, field.name, field.desc);
            if (!instance.fields.containsKey(key)) {
                instance.fields.put(key, defaultValue(field.desc));
            }
            return instance.fields;
        }
        throw unsupported("receiver for field " + field.owner + "." + field.name);
    }

    private FieldNode resolveField(FieldInsnNode field) {
        ClassNode owner = findClass(field.owner);
        boolean isStatic = field.getOpcode() == GETSTATIC || field.getOpcode() == PUTSTATIC;
        for (FieldNode declaration : owner.fields) {
            if (!declaration.name.equals(field.name) || !declaration.desc.equals(field.desc)
                    || ((declaration.access & ACC_STATIC) != 0) != isStatic) {
                continue;
            }
            if (context.isFieldExcluded(field.owner, field.name, field.desc)) {
                break;
            }
            return declaration;
        }
        throw unsupported("field " + field.owner + "." + field.name + field.desc);
    }

    private void initialize(String name) {
        if (name.equals("java/lang/Object") || staticFields.containsKey(name)) {
            return;
        }
        enter();
        try {
            ClassNode owner = findClass(name);
            Map<String, Object> fields = new HashMap<>();
            staticFields.put(name, fields);
            for (FieldNode field : owner.fields) {
                if ((field.access & ACC_STATIC) != 0) {
                    fields.put(fieldKey(owner.name, field.name, field.desc),
                            field.value != null ? literal(field.value) : defaultValue(field.desc));
                }
            }
            if (owner.superName != null) {
                initialize(owner.superName);
            }
            MethodNode clinit = declaredMethod(owner, "<clinit>", "()V");
            if (clinit != null) {
                execute(owner, clinit, null, new Object[0]);
            }
        } finally {
            depth--;
        }
    }

    Object invoke(int opcode, String owner, String name, String desc, Object receiver, Object[] args) {
        enter();
        try {
            if (owner.startsWith("java/") || owner.startsWith("[")) {
                return invokeLibrary(owner, name, desc, receiver, args);
            }
            ClassNode declaredOwner = findClass(owner);
            if (opcode == INVOKESTATIC) {
                initialize(owner);
            } else if (!(receiver instanceof Instance) || !isInstance(owner, receiver)) {
                throw unsupported("receiver for " + owner + "." + name);
            }
            ClassNode target = opcode == INVOKEVIRTUAL || opcode == INVOKEINTERFACE
                    ? findClass(((Instance) receiver).type) : declaredOwner;
            while (target != null && !target.name.equals("java/lang/Object")) {
                MethodNode method = declaredMethod(target, name, desc);
                if (method != null) {
                    if (((method.access & ACC_STATIC) != 0) != (opcode == INVOKESTATIC)) {
                        break;
                    }
                    return execute(target, method, receiver, args);
                }
                target = target.superName == null || target.superName.equals("java/lang/Object")
                        ? null : findClass(target.superName);
            }
            throw unsupported("method " + owner + "." + name + desc);
        } finally {
            depth--;
        }
    }

    private void enter() {
        if (depth >= MAX_DEPTH) {
            throw unsupported("call depth exceeded");
        }
        depth++;
    }

    private Object execute(ClassNode owner, MethodNode method, Object receiver, Object[] args) {
        if (context.isMethodExcluded(owner, method)
                || (method.access & (ACC_NATIVE | ACC_ABSTRACT | ACC_SYNCHRONIZED)) != 0
                || method.tryCatchBlocks != null && !method.tryCatchBlocks.isEmpty()) {
            throw unsupported("method " + owner.name + "." + method.name + method.desc);
        }
        MpcPrimitiveCache.Key key = primitiveCache.key(owner.name, method, args, staticFields.get(owner.name));
        if (key != null) {
            Object cached = primitiveCache.get(key);
            if (cached != null) {
                return cached;
            }
        }
        ConstantInterpreter.Result result = interpreter.execute(owner, method, receiver, args, true);
        if (!result.completed) {
            throw unsupported("bytecode in " + owner.name + "." + method.name + method.desc);
        }
        if (key != null) {
            primitiveCache.put(key, result.returnValue);
        }
        return result.returnValue;
    }

    private ClassNode findClass(String name) {
        ClassNode node = context.findClass(name).orElseThrow(() -> unsupported("class " + name));
        if (context.isClassExcluded(node)) {
            throw unsupported("excluded class " + name);
        }
        visitedHelpers.add(name);
        return node;
    }

    private static MethodNode declaredMethod(ClassNode owner, String name, String desc) {
        for (MethodNode method : owner.methods) {
            if (method.name.equals(name) && method.desc.equals(desc)) {
                return method;
            }
        }
        return null;
    }

    @SuppressWarnings("unchecked")
    private Object invokeLibrary(String owner, String name, String desc, Object receiver, Object[] args) {
        String signature = name + desc;
        if (receiver instanceof List<?> list
                && (owner.equals("java/util/ArrayList") || owner.equals("java/util/Vector"))) {
            List<Object> values = (List<Object>) list;
            return switch (signature) {
                case "<init>()V" -> null;
                case "<init>(Ljava/util/Collection;)V" -> {
                    List<?> source = (List<?>) args[0];
                    reserve(source.size());
                    values.addAll(source);
                    yield null;
                }
                case "add(Ljava/lang/Object;)Z" -> {
                    reserve(1);
                    yield values.add(args[0]) ? 1 : 0;
                }
                case "get(I)Ljava/lang/Object;" -> values.get((Integer) args[0]);
                case "set(ILjava/lang/Object;)Ljava/lang/Object;" -> values.set((Integer) args[0], args[1]);
                case "size()I" -> values.size();
                default -> throw unsupported("library method " + owner + "." + signature);
            };
        }
        if (owner.equals("java/util/concurrent/ConcurrentHashMap") && receiver instanceof Map<?, ?> map) {
            Map<MapKey, Object> values = (Map<MapKey, Object>) map;
            return switch (signature) {
                case "<init>()V" -> null;
                case "get(Ljava/lang/Object;)Ljava/lang/Object;" -> values.get(new MapKey((Instance) args[0]));
                case "put(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" -> {
                    reserve(1);
                    if (args[1] == null) {
                        throw unsupported("null map value");
                    }
                    yield values.put(new MapKey((Instance) args[0]), args[1]);
                }
                default -> throw unsupported("library method " + owner + "." + signature);
            };
        }
        if (owner.equals("java/lang/Object") && signature.equals("<init>()V") && receiver instanceof Instance) {
            return null;
        }
        if (signature.equals("clone()Ljava/lang/Object;") && receiver instanceof int[] array
                && (owner.equals("[I") || owner.equals("java/lang/Object"))) {
            reserve(array.length);
            return array.clone();
        }
        if (owner.equals("java/lang/System")
                && signature.equals("arraycopy(Ljava/lang/Object;ILjava/lang/Object;II)V")
                && args[0] instanceof int[] source && args[2] instanceof int[] target) {
            System.arraycopy(source, (Integer) args[1], target, (Integer) args[3], (Integer) args[4]);
            arrayWritten(target);
            return null;
        }
        throw unsupported("library method " + owner + "." + signature);
    }

    private IllegalStateException unsupported(String operation) {
        if (failure == null) {
            failure = operation;
        }
        return new IllegalStateException(operation);
    }

    private static Object defaultValue(String descriptor) {
        return switch (descriptor.charAt(0)) {
            case 'J' -> 0L;
            case 'F' -> 0.0f;
            case 'D' -> 0.0d;
            case 'L', '[' -> null;
            default -> 0;
        };
    }

    static String fieldKey(String owner, String name, String descriptor) {
        return owner + "." + name + ":" + descriptor;
    }

    private static final class Instance {
        private final String type;
        private final Map<String, Object> fields;

        private Instance(String type, Map<String, Object> fields) {
            this.type = type;
            this.fields = fields;
        }
    }

    private final class MapKey {
        private final Instance value;

        private MapKey(Instance value) {
            this.value = value;
        }

        @Override
        public int hashCode() {
            return (int) invoke(INVOKEVIRTUAL, value.type, "hashCode", "()I", value, new Object[0]);
        }

        @Override
        public boolean equals(Object other) {
            return other instanceof MapKey key && (value == key.value
                    || (int) invoke(INVOKEVIRTUAL, value.type, "equals", "(Ljava/lang/Object;)Z",
                    value, new Object[]{key.value}) != 0);
        }
    }
}
