package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.MethodNode;

import java.util.Optional;

public final class StaticFieldInlinerTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "static-field-inline";
    }

    @Override
    public int transform(TransformContext context) {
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
                    if (!(insn instanceof FieldInsnNode field) || field.getOpcode() != GETSTATIC) {
                        continue;
                    }
                    if (context.isFieldExcluded(field.owner, field.name, field.desc)) {
                        continue;
                    }
                    Optional<Object> known = context.knownValues().getStatic(field.owner, field.name, field.desc);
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
