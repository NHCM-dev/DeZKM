package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Handle;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TypeInsnNode;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;

/** Restores compiler metadata that ZKM commonly strips without changing executable code. */
public final class ZkmMetadataRepairTransformer implements Transformer, Opcodes {
    private static final Map<String, GenericKind> GENERIC_INTERFACES = genericInterfaces();

    @Override
    public String name() {
        return "zkm-metadata-repair";
    }

    @Override
    public int transform(TransformContext context) {
        Counters counters = new Counters();
        for (JarClass jarClass : context.classes()) {
            if (!context.isClassExcluded(jarClass)) {
                repairEnum(context, jarClass.node(), counters);
            }
        }
        repairLambdaHelpers(context, counters);
        for (JarClass jarClass : context.classes()) {
            if (!context.isClassExcluded(jarClass)) {
                repairBridgeGenerics(context, jarClass.node(), counters);
            }
        }
        if (counters.total() > 0 || context.options().verbose) {
            context.note("ZKM metadata: restored " + counters.enumClasses + " enum classes, "
                    + counters.enumFields + " enum constant fields, "
                    + counters.enumValueFields + " enum values fields, "
                    + counters.lambdaMethods + " lambda helper flags, "
                    + counters.bridgeMethods + " bridge flags, and "
                    + counters.signatures + " generic signatures.");
        }
        return counters.total();
    }

    private static void repairEnum(TransformContext context, ClassNode owner, Counters counters) {
        boolean enumLike = (owner.access & ACC_ENUM) != 0 || isStrippedEnum(owner);
        if (!enumLike) {
            return;
        }
        if ((owner.access & ACC_ENUM) == 0) {
            owner.access |= ACC_ENUM;
            counters.enumClasses++;
        }

        MethodNode clinit = findMethod(owner, "<clinit>", "()V").orElse(null);
        if (clinit != null && !context.isMethodExcluded(owner, clinit)) {
            for (AbstractInsnNode insn : clinit.instructions.toArray()) {
                if (!(insn instanceof FieldInsnNode put)
                        || put.getOpcode() != PUTSTATIC
                        || !put.owner.equals(owner.name)
                        || !put.desc.equals("L" + owner.name + ";")) {
                    continue;
                }
                AbstractInsnNode producer = AsmHelper.previousReal(put);
                if (!(producer instanceof MethodInsnNode init)
                        || init.getOpcode() != INVOKESPECIAL
                        || !init.owner.equals(owner.name)
                        || !init.name.equals("<init>")) {
                    continue;
                }
                FieldNode field = findField(owner, put.name, put.desc).orElse(null);
                if (field != null
                        && !context.isFieldExcluded(owner, field)
                        && (field.access & ACC_ENUM) == 0) {
                    field.access |= ACC_ENUM;
                    counters.enumFields++;
                }
            }
        }

        FieldNode valuesField = findEnumValuesField(owner);
        if (valuesField != null
                && !context.isFieldExcluded(owner, valuesField)
                && (valuesField.access & ACC_SYNTHETIC) == 0) {
            valuesField.access |= ACC_SYNTHETIC;
            counters.enumValueFields++;
        }
        if (owner.signature == null) {
            owner.signature = enumSignature(owner);
            counters.signatures++;
        }
    }

    private static boolean isStrippedEnum(ClassNode owner) {
        if (!"java/lang/Enum".equals(owner.superName)) {
            return false;
        }
        String arrayDesc = "[L" + owner.name + ";";
        boolean hasValues = findMethod(owner, "values", "()" + arrayDesc).isPresent();
        boolean hasValueOf = findMethod(owner, "valueOf",
                "(Ljava/lang/String;)L" + owner.name + ";").isPresent();
        boolean hasEnumConstructor = owner.methods.stream().anyMatch(method -> method.name.equals("<init>")
                && method.desc.startsWith("(Ljava/lang/String;I"));
        return hasValues && hasValueOf && hasEnumConstructor;
    }

    private static FieldNode findEnumValuesField(ClassNode owner) {
        String arrayDesc = "[L" + owner.name + ";";
        MethodNode values = findMethod(owner, "values", "()" + arrayDesc).orElse(null);
        if (values == null) {
            return null;
        }
        boolean sawClone = false;
        FieldInsnNode read = null;
        for (AbstractInsnNode insn : AsmHelper.realInstructions(values)) {
            if (insn instanceof FieldInsnNode field
                    && field.getOpcode() == GETSTATIC
                    && field.owner.equals(owner.name)
                    && field.desc.equals(arrayDesc)) {
                read = field;
            }
            if (insn instanceof MethodInsnNode call
                    && call.getOpcode() == INVOKEVIRTUAL
                    && call.name.equals("clone")
                    && call.desc.equals("()Ljava/lang/Object;")) {
                sawClone = true;
            }
        }
        return read != null && sawClone ? findField(owner, read.name, read.desc).orElse(null) : null;
    }

    private static String enumSignature(ClassNode owner) {
        StringBuilder signature = new StringBuilder("Ljava/lang/Enum<L")
                .append(owner.name).append(";>;");
        for (String iface : owner.interfaces) {
            signature.append('L').append(iface).append(';');
        }
        return signature.toString();
    }

    private static void repairLambdaHelpers(TransformContext context, Counters counters) {
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof InvokeDynamicInsnNode indy) || !isLambdaMetafactory(indy)) {
                        continue;
                    }
                    Handle implementation = lambdaImplementation(indy);
                    if (implementation == null
                            || implementation.getName().equals("<init>")
                            || !implementation.getName().startsWith("lambda$")) {
                        continue;
                    }
                    ClassNode targetOwner = context.findClass(implementation.getOwner()).orElse(null);
                    MethodNode target = context.findMethod(implementation.getOwner(),
                            implementation.getName(), implementation.getDesc()).orElse(null);
                    if (targetOwner != null
                            && target != null
                            && !context.isMethodExcluded(targetOwner, target)
                            && (target.access & ACC_SYNTHETIC) == 0) {
                        target.access |= ACC_SYNTHETIC;
                        counters.lambdaMethods++;
                    }
                }
            }
        }
    }

    private static boolean isLambdaMetafactory(InvokeDynamicInsnNode indy) {
        return indy.bsm != null
                && indy.bsm.getOwner().equals("java/lang/invoke/LambdaMetafactory")
                && (indy.bsm.getName().equals("metafactory") || indy.bsm.getName().equals("altMetafactory"));
    }

    private static Handle lambdaImplementation(InvokeDynamicInsnNode indy) {
        return indy.bsmArgs.length >= 2 && indy.bsmArgs[1] instanceof Handle handle ? handle : null;
    }

    private static void repairBridgeGenerics(TransformContext context, ClassNode owner, Counters counters) {
        if (owner.signature != null || owner.interfaces.isEmpty()) {
            return;
        }
        Map<String, List<Type>> inferred = new LinkedHashMap<>();
        List<MethodNode> bridges = new ArrayList<>();
        for (String iface : owner.interfaces) {
            GenericKind kind = GENERIC_INTERFACES.get(iface);
            if (kind == null) {
                continue;
            }
            MethodNode erased = findMethod(owner, kind.methodName, kind.erasedDesc).orElse(null);
            if (erased == null || context.isMethodExcluded(owner, erased)) {
                continue;
            }
            BridgeTarget target = findBridgeTarget(owner, erased);
            if (target == null) {
                continue;
            }
            List<Type> arguments = inferTypeArguments(kind, target.call);
            if (arguments != null && arguments.stream().allMatch(ZkmMetadataRepairTransformer::isGenericReference)) {
                inferred.put(iface, arguments);
                bridges.add(erased);
            }
        }
        if (inferred.isEmpty()) {
            return;
        }
        owner.signature = classSignature(owner, inferred);
        counters.signatures++;
        for (MethodNode bridge : bridges) {
            int required = ACC_BRIDGE | ACC_SYNTHETIC;
            if ((bridge.access & required) != required) {
                bridge.access |= required;
                counters.bridgeMethods++;
            }
        }
    }

    private static BridgeTarget findBridgeTarget(ClassNode owner, MethodNode bridge) {
        MethodInsnNode target = null;
        int calls = 0;
        for (AbstractInsnNode insn : AsmHelper.realInstructions(bridge)) {
            if (!(insn instanceof MethodInsnNode call)) {
                continue;
            }
            calls++;
            if ((call.getOpcode() == INVOKEVIRTUAL || call.getOpcode() == INVOKESPECIAL)
                    && call.owner.equals(owner.name)
                    && call.name.equals(bridge.name)
                    && !call.desc.equals(bridge.desc)) {
                target = call;
            }
        }
        if (target == null || calls != 1 || !castsMatchTarget(bridge, target)) {
            return null;
        }
        return new BridgeTarget(target);
    }

    private static boolean castsMatchTarget(MethodNode bridge, MethodInsnNode target) {
        Type[] erasedArgs = Type.getArgumentTypes(bridge.desc);
        Type[] targetArgs = Type.getArgumentTypes(target.desc);
        if (erasedArgs.length != targetArgs.length) {
            return false;
        }
        List<String> casts = new ArrayList<>();
        for (AbstractInsnNode insn : bridge.instructions.toArray()) {
            if (insn instanceof TypeInsnNode type && type.getOpcode() == CHECKCAST) {
                casts.add(type.desc);
            }
        }
        for (int i = 0; i < erasedArgs.length; i++) {
            if (erasedArgs[i].getSort() != Type.OBJECT || targetArgs[i].equals(erasedArgs[i])) {
                continue;
            }
            String expected = targetArgs[i].getSort() == Type.ARRAY
                    ? targetArgs[i].getDescriptor() : targetArgs[i].getInternalName();
            if (!casts.contains(expected)) {
                return false;
            }
        }
        Type erasedReturn = Type.getReturnType(bridge.desc);
        Type targetReturn = Type.getReturnType(target.desc);
        return erasedReturn.equals(targetReturn)
                || (erasedReturn.getSort() == Type.OBJECT && isGenericReference(targetReturn));
    }

    private static List<Type> inferTypeArguments(GenericKind kind, MethodInsnNode target) {
        Type[] args = Type.getArgumentTypes(target.desc);
        Type result = Type.getReturnType(target.desc);
        return switch (kind.shape) {
            case ARG -> args.length == 1 ? List.of(args[0]) : null;
            case SAME_TWO_ARGS -> args.length == 2 && args[0].equals(args[1]) ? List.of(args[0]) : null;
            case TWO_ARGS -> args.length == 2 ? List.of(args[0], args[1]) : null;
            case RESULT -> isGenericReference(result) ? List.of(result) : null;
            case ARG_RESULT -> args.length == 1 && isGenericReference(result)
                    ? List.of(args[0], result) : null;
            case TWO_ARGS_RESULT -> args.length == 2 && isGenericReference(result)
                    ? List.of(args[0], args[1], result) : null;
            case SAME_ARG_RESULT -> args.length == 1 && args[0].equals(result)
                    ? List.of(result) : null;
            case SAME_TWO_ARGS_RESULT -> args.length == 2
                    && args[0].equals(args[1]) && args[0].equals(result) ? List.of(result) : null;
        };
    }

    private static boolean isGenericReference(Type type) {
        if (type.getSort() != Type.OBJECT && type.getSort() != Type.ARRAY) {
            return false;
        }
        return !type.equals(Type.getType(Object.class));
    }

    private static String classSignature(ClassNode owner, Map<String, List<Type>> inferred) {
        StringBuilder signature = new StringBuilder();
        signature.append('L').append(owner.superName == null ? "java/lang/Object" : owner.superName).append(';');
        for (String iface : owner.interfaces) {
            signature.append('L').append(iface);
            List<Type> arguments = inferred.get(iface);
            if (arguments != null) {
                signature.append('<');
                for (Type argument : arguments) {
                    signature.append(argument.getDescriptor());
                }
                signature.append('>');
            }
            signature.append(';');
        }
        return signature.toString();
    }

    private static Optional<MethodNode> findMethod(ClassNode owner, String name, String desc) {
        return owner.methods.stream().filter(method -> method.name.equals(name) && method.desc.equals(desc)).findFirst();
    }

    private static Optional<FieldNode> findField(ClassNode owner, String name, String desc) {
        return owner.fields.stream().filter(field -> field.name.equals(name) && field.desc.equals(desc)).findFirst();
    }

    private static Map<String, GenericKind> genericInterfaces() {
        Map<String, GenericKind> result = new LinkedHashMap<>();
        result.put("java/lang/Comparable", new GenericKind("compareTo", "(Ljava/lang/Object;)I", Shape.ARG));
        result.put("java/util/Comparator", new GenericKind("compare", "(Ljava/lang/Object;Ljava/lang/Object;)I", Shape.SAME_TWO_ARGS));
        result.put("java/util/function/Consumer", new GenericKind("accept", "(Ljava/lang/Object;)V", Shape.ARG));
        result.put("java/util/function/BiConsumer", new GenericKind("accept", "(Ljava/lang/Object;Ljava/lang/Object;)V", Shape.TWO_ARGS));
        result.put("java/util/function/Predicate", new GenericKind("test", "(Ljava/lang/Object;)Z", Shape.ARG));
        result.put("java/util/function/BiPredicate", new GenericKind("test", "(Ljava/lang/Object;Ljava/lang/Object;)Z", Shape.TWO_ARGS));
        result.put("java/util/function/Function", new GenericKind("apply", "(Ljava/lang/Object;)Ljava/lang/Object;", Shape.ARG_RESULT));
        result.put("java/util/function/BiFunction", new GenericKind("apply", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;", Shape.TWO_ARGS_RESULT));
        result.put("java/util/function/Supplier", new GenericKind("get", "()Ljava/lang/Object;", Shape.RESULT));
        result.put("java/util/concurrent/Callable", new GenericKind("call", "()Ljava/lang/Object;", Shape.RESULT));
        result.put("java/util/function/UnaryOperator", new GenericKind("apply", "(Ljava/lang/Object;)Ljava/lang/Object;", Shape.SAME_ARG_RESULT));
        result.put("java/util/function/BinaryOperator", new GenericKind("apply", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;", Shape.SAME_TWO_ARGS_RESULT));
        result.put("java/util/function/ToIntFunction", new GenericKind("applyAsInt", "(Ljava/lang/Object;)I", Shape.ARG));
        result.put("java/util/function/ToLongFunction", new GenericKind("applyAsLong", "(Ljava/lang/Object;)J", Shape.ARG));
        result.put("java/util/function/ToDoubleFunction", new GenericKind("applyAsDouble", "(Ljava/lang/Object;)D", Shape.ARG));
        result.put("com/google/common/base/Function", new GenericKind("apply", "(Ljava/lang/Object;)Ljava/lang/Object;", Shape.ARG_RESULT));
        result.put("com/google/common/base/Predicate", new GenericKind("apply", "(Ljava/lang/Object;)Z", Shape.ARG));
        result.put("com/google/common/base/Supplier", new GenericKind("get", "()Ljava/lang/Object;", Shape.RESULT));
        return Map.copyOf(result);
    }

    private enum Shape {
        ARG,
        SAME_TWO_ARGS,
        TWO_ARGS,
        RESULT,
        ARG_RESULT,
        TWO_ARGS_RESULT,
        SAME_ARG_RESULT,
        SAME_TWO_ARGS_RESULT
    }

    private record GenericKind(String methodName, String erasedDesc, Shape shape) {
    }

    private record BridgeTarget(MethodInsnNode call) {
    }

    private static final class Counters {
        private int enumClasses;
        private int enumFields;
        private int enumValueFields;
        private int lambdaMethods;
        private int bridgeMethods;
        private int signatures;

        private int total() {
            return enumClasses + enumFields + enumValueFields + lambdaMethods + bridgeMethods + signatures;
        }
    }
}
