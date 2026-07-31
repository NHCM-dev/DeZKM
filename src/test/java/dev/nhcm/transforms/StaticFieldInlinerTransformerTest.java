package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.MethodNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

class StaticFieldInlinerTransformerTest implements Opcodes {
    @Test
    void doesNotInlineFinalValuesIntoTheirOwnInitializer() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/StaticInitialization";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC, "value", "I", null, null));
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC, "before", "I", null, null));

        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        clinit.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "value", "I"));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC, owner.name, "before", "I"));
        clinit.instructions.add(new InsnNode(ICONST_5));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC, owner.name, "value", "I"));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxLocals = 0;
        clinit.maxStack = 1;
        owner.methods.add(clinit);

        MethodNode getter = new MethodNode(ACC_PUBLIC | ACC_STATIC, "value", "()I", null, null);
        getter.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "value", "I"));
        getter.instructions.add(new InsnNode(IRETURN));
        getter.maxLocals = 0;
        getter.maxStack = 1;
        owner.methods.add(getter);

        TransformContext context = TransformerTestSupport.context(owner);
        context.knownValues().putStatic(owner.name, "value", "I", 5);

        assertEquals(1, new StaticFieldInlinerTransformer().transform(context));
        assertTrue(hasFieldRead(clinit, owner.name, "value", "I"));
        assertFalse(hasFieldRead(getter, owner.name, "value", "I"));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    private static boolean hasFieldRead(MethodNode method, String owner, String name, String desc) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof FieldInsnNode field
                    && field.getOpcode() == GETSTATIC
                    && field.owner.equals(owner)
                    && field.name.equals(name)
                    && field.desc.equals(desc)) {
                return true;
            }
        }
        return false;
    }
}
