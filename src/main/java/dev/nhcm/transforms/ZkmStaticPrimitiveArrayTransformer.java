package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.analysis.PureStaticArrayEvaluator;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.IntInsnNode;
import org.objectweb.asm.tree.MethodNode;

import java.lang.reflect.Array;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;

/**
 * Replaces side-effect-free ZKM DES primitive-array initializers with literals.
 */
public final class ZkmStaticPrimitiveArrayTransformer implements Transformer, Opcodes {
    private final PureStaticArrayEvaluator evaluator = new PureStaticArrayEvaluator();

    @Override
    public String name() {
        return "zkm-static-primitive-arrays";
    }

    @Override
    public int transform(TransformContext context) {
        if (!context.options().executeIsolatedCode) {
            return 0;
        }

        int arrays = 0;
        int rejected = 0;
        int failed = 0;
        List<String> examples = new ArrayList<>();
        for (JarClass jarClass : context.classes()) {
            ClassNode owner = jarClass.node();
            if (context.isClassExcluded(owner)) {
                continue;
            }
            MethodNode clinit = findClinit(owner);
            if (clinit == null || context.isMethodExcluded(owner, clinit)) {
                continue;
            }

            PureStaticArrayEvaluator.Outcome outcome = evaluator.evaluate(owner, clinit);
            if (outcome.status() == PureStaticArrayEvaluator.Status.NOT_CANDIDATE) {
                continue;
            }
            if (outcome.status() == PureStaticArrayEvaluator.Status.REJECTED) {
                rejected++;
                addExample(examples, owner, "rejected", outcome.reason());
                debug(context, owner, "rejected", outcome.reason());
                continue;
            }
            if (outcome.status() == PureStaticArrayEvaluator.Status.FAILED) {
                failed++;
                addExample(examples, owner, "failed", outcome.reason());
                debug(context, owner, "failed", outcome.reason());
                continue;
            }
            if (hasExcludedField(context, owner, outcome.values())) {
                rejected++;
                addExample(examples, owner, "rejected", "an output field is excluded");
                debug(context, owner, "rejected", "an output field is excluded");
                continue;
            }

            MethodNode backup = copyMethod(clinit);
            replaceWithLiterals(owner, clinit, outcome.values());
            java.util.List<BytecodeValidator.Issue> issues = BytecodeValidator.validate(owner);
            if (!issues.isEmpty()) {
                owner.methods.set(owner.methods.indexOf(clinit), backup);
                failed++;
                String reason = "bytecode validation failed: " + issues.get(0).message();
                addExample(examples, owner, "rolled back", reason);
                debug(context, owner, "rolled back", reason);
                continue;
            }

            for (Map.Entry<PureStaticArrayEvaluator.FieldKey, Object> entry
                    : outcome.values().entrySet()) {
                PureStaticArrayEvaluator.FieldKey field = entry.getKey();
                context.knownValues().putStatic(
                        owner.name, field.name(), field.desc(), entry.getValue());
                arrays++;
            }
        }

        if (context.options().verbose && (arrays > 0 || rejected > 0 || failed > 0)) {
            context.note("ZKM pure static arrays: materialized " + arrays
                    + " primitive arrays; rejected " + rejected
                    + " non-pure candidates; " + failed + " evaluation failures.");
            if (!examples.isEmpty()) {
                context.note("ZKM pure static-array examples: " + String.join(" | ", examples));
            }
        }
        return arrays;
    }

    private static void replaceWithLiterals(
            ClassNode owner,
            MethodNode clinit,
            Map<PureStaticArrayEvaluator.FieldKey, Object> values) {
        InsnList replacement = new InsnList();
        for (Map.Entry<PureStaticArrayEvaluator.FieldKey, Object> entry : values.entrySet()) {
            PureStaticArrayEvaluator.FieldKey field = entry.getKey();
            Object array = entry.getValue();
            replacement.add(AsmHelper.pushConstant(Array.getLength(array)));
            replacement.add(new IntInsnNode(NEWARRAY, newArrayType(field.desc())));
            for (int index = 0; index < Array.getLength(array); index++) {
                Object value = Array.get(array, index);
                if (isDefaultValue(field.desc(), value)) {
                    continue;
                }
                replacement.add(new InsnNode(DUP));
                replacement.add(AsmHelper.pushConstant(index));
                appendArrayValue(replacement, field.desc(), value);
                replacement.add(new InsnNode(arrayStoreOpcode(field.desc())));
            }
            replacement.add(new FieldInsnNode(
                    PUTSTATIC, owner.name, field.name(), field.desc()));
        }
        replacement.add(new InsnNode(RETURN));

        clinit.instructions.clear();
        clinit.instructions.add(replacement);
        clinit.tryCatchBlocks.clear();
        if (clinit.localVariables != null) {
            clinit.localVariables.clear();
        }
        clinit.maxLocals = 0;
        clinit.maxStack = 6;
    }

    private static void appendArrayValue(InsnList instructions,
                                         String desc,
                                         Object value) {
        switch (desc.charAt(1)) {
            case 'Z' -> instructions.add(AsmHelper.pushConstant(
                    Boolean.TRUE.equals(value) ? 1 : 0));
            case 'B', 'C', 'S', 'I', 'J' ->
                    instructions.add(AsmHelper.pushConstant(value));
            case 'F' -> {
                int bits = Float.floatToRawIntBits((Float) value);
                instructions.add(AsmHelper.pushConstant(bits));
                instructions.add(new org.objectweb.asm.tree.MethodInsnNode(
                        INVOKESTATIC, "java/lang/Float", "intBitsToFloat", "(I)F", false));
            }
            case 'D' -> {
                long bits = Double.doubleToRawLongBits((Double) value);
                instructions.add(AsmHelper.pushConstant(bits));
                instructions.add(new org.objectweb.asm.tree.MethodInsnNode(
                        INVOKESTATIC, "java/lang/Double", "longBitsToDouble", "(J)D", false));
            }
            default -> throw new IllegalArgumentException("Unsupported array descriptor: " + desc);
        }
    }

    private static boolean isDefaultValue(String desc, Object value) {
        return switch (desc.charAt(1)) {
            case 'Z' -> !((Boolean) value);
            case 'B' -> ((Byte) value) == 0;
            case 'C' -> ((Character) value) == 0;
            case 'S' -> ((Short) value) == 0;
            case 'I' -> ((Integer) value) == 0;
            case 'J' -> ((Long) value) == 0L;
            case 'F' -> Float.floatToRawIntBits((Float) value) == 0;
            case 'D' -> Double.doubleToRawLongBits((Double) value) == 0L;
            default -> false;
        };
    }

    private static int newArrayType(String desc) {
        return switch (desc.charAt(1)) {
            case 'Z' -> T_BOOLEAN;
            case 'B' -> T_BYTE;
            case 'C' -> T_CHAR;
            case 'S' -> T_SHORT;
            case 'I' -> T_INT;
            case 'F' -> T_FLOAT;
            case 'J' -> T_LONG;
            case 'D' -> T_DOUBLE;
            default -> throw new IllegalArgumentException("Unsupported array descriptor: " + desc);
        };
    }

    private static int arrayStoreOpcode(String desc) {
        return switch (desc.charAt(1)) {
            case 'Z', 'B' -> BASTORE;
            case 'C' -> CASTORE;
            case 'S' -> SASTORE;
            case 'I' -> IASTORE;
            case 'F' -> FASTORE;
            case 'J' -> LASTORE;
            case 'D' -> DASTORE;
            default -> throw new IllegalArgumentException("Unsupported array descriptor: " + desc);
        };
    }

    private static boolean hasExcludedField(
            TransformContext context,
            ClassNode owner,
            Map<PureStaticArrayEvaluator.FieldKey, Object> values) {
        for (PureStaticArrayEvaluator.FieldKey field : values.keySet()) {
            if (context.isFieldExcluded(owner.name, field.name(), field.desc())) {
                return true;
            }
        }
        return false;
    }

    private static MethodNode copyMethod(MethodNode method) {
        MethodNode copy = new MethodNode(
                ASM9, method.access, method.name, method.desc,
                method.signature,
                method.exceptions == null ? null : method.exceptions.toArray(String[]::new));
        method.accept(copy);
        return copy;
    }

    private static MethodNode findClinit(ClassNode owner) {
        for (MethodNode method : owner.methods) {
            if (method.name.equals("<clinit>") && method.desc.equals("()V")) {
                return method;
            }
        }
        return null;
    }

    private static void debug(TransformContext context,
                              ClassNode owner,
                              String action,
                              String reason) {
        if (context.options().debug) {
            context.log().debug("pure static-array evaluation " + action
                    + " " + owner.name + ": " + reason);
        }
    }

    private static void addExample(List<String> examples,
                                   ClassNode owner,
                                   String action,
                                   String reason) {
        if (examples.size() < 5) {
            examples.add(action + " " + owner.name + ": " + reason);
        }
    }
}
