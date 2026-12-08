package dev.nhcm.transforms;

import dev.nhcm.analysis.ReferenceCounter;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.MethodNode;

import java.util.Optional;

public final class StaticFieldInlinerTransformer implements Transformer, Opcodes {
    private final boolean includeMpcKeys;

    public StaticFieldInlinerTransformer() {
        this(false);
    }

    public StaticFieldInlinerTransformer(boolean includeMpcKeys) {
        this.includeMpcKeys = includeMpcKeys;
    }

    @Override
    public String name() {
        return "static-field-inline";
    }

    @Override
    public int transform(TransformContext context) {
        ReferenceCounter.Usage usage = ReferenceCounter.scan(context);
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)
                        || method.name.equals("<clinit>") && !includeMpcKeys) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof FieldInsnNode field) || field.getOpcode() != GETSTATIC) {
                        continue;
                    }
                    if (!field.owner.equals(jarClass.node().name)) {
                        continue;
                    }
                    if (context.isFieldExcluded(field.owner, field.name, field.desc)) {
                        continue;
                    }
                    if (!safeConstantField(context, usage, field)) {
                        continue;
                    }
                    if (method.name.equals("<clinit>")
                            && (usage.fieldWrites(field.owner, field.name, field.desc) != 0
                                || constantValue(context, field).isEmpty())) {
                        continue;
                    }
                    Optional<Object> known = context.knownValues().getStatic(field.owner, field.name, field.desc);
                    if (known.isEmpty()) {
                        known = constantValue(context, field);
                    }
                    if (known.isEmpty() || !canInline(known.get())) {
                        continue;
                    }
                    InsnList replacement = new InsnList();
                    replacement.add(AsmHelper.pushConstant(known.get()));
                    method.instructions.insertBefore(field, replacement);
                    method.instructions.remove(field);
                    changes++;
                }
            }
        }
        return changes;
    }

    private static Optional<Object> constantValue(TransformContext context, FieldInsnNode reference) {
        return context.findClass(reference.owner).flatMap(owner -> {
            for (FieldNode field : owner.fields) {
                if (field.name.equals(reference.name)
                        && field.desc.equals(reference.desc)
                        && field.value != null) {
                    return Optional.of(field.value);
                }
            }
            return Optional.empty();
        });
    }

    private boolean safeConstantField(TransformContext context,
                                             ReferenceCounter.Usage usage,
                                             FieldInsnNode reference) {
        if (usage.fieldWrites(reference.owner, reference.name, reference.desc) > 1) {
            return false;
        }
        return context.findClass(reference.owner).map(owner -> {
            for (FieldNode field : owner.fields) {
                if (field.name.equals(reference.name) && field.desc.equals(reference.desc)) {
                    return (field.access & ACC_STATIC) != 0 && (field.access & ACC_VOLATILE) == 0
                            && ((field.access & ACC_PRIVATE) != 0
                                || includeMpcKeys && context.options().closedWorld
                                && context.isMpcKeyField(reference.owner, reference.name, reference.desc));
                }
            }
            return false;
        }).orElse(false);
    }

    private static boolean canInline(Object value) {
        return value instanceof String
                || value instanceof Integer
                || value instanceof Long
                || value instanceof Float
                || value instanceof Double
                || value instanceof Boolean
                || value instanceof Byte
                || value instanceof Short
                || value instanceof Character;
    }
}
