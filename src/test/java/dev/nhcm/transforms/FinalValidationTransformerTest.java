package dev.nhcm.transforms;

import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.MethodNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

class FinalValidationTransformerTest implements Opcodes {
    @Test
    void restoresOriginalClassAfterMalformedTransformation() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/ValidationRestore";
        owner.superName = "java/lang/Object";
        MethodNode value = new MethodNode(ACC_PUBLIC | ACC_STATIC, "value", "()I", null, null);
        value.instructions.add(new InsnNode(ICONST_1));
        value.instructions.add(new InsnNode(IRETURN));
        value.maxStack = 1;
        owner.methods.add(value);

        TransformContext context = TransformerTestSupport.context(owner);
        value.instructions.remove(value.instructions.getLast());

        assertEquals(1, new FinalValidationTransformer().transform(context));
        assertTrue(context.isSafetyRestored(owner.name));
        MethodNode restored = context.findMethod(owner.name, "value", "()I").orElseThrow();
        assertEquals(IRETURN, restored.instructions.getLast().getOpcode());
    }
}
