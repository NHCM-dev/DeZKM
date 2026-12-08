package dev.nhcm.transforms;

import dev.nhcm.core.TransformContext;
import dev.nhcm.util.ValueResolver;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ZkmControlFieldTransformerTest implements Opcodes {
    @Test
    void provesMutuallyGuardedPublicFieldsAndRejectsAnUnconditionalWrite() {
        assertEquals(2, context(false).controlFields().size());
        assertTrue(context(true).controlFields().isEmpty());
    }

    @Test
    void preservesBooleanInitializationBeforeUsingThePostInitializationValue() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/SelfGuard";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PUBLIC | ACC_STATIC, "flag", "Z", null, null));
        owner.methods.add(setter(owner.name, "flag", "Z", ILOAD));

        MethodNode check = new MethodNode(ACC_PUBLIC | ACC_STATIC, "inverted", "()Z", null, null);
        LabelNode set = new LabelNode();
        check.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "flag", "Z"));
        check.instructions.add(new JumpInsnNode(IFNE, set));
        check.instructions.add(new InsnNode(ICONST_1));
        check.instructions.add(new InsnNode(IRETURN));
        check.instructions.add(set);
        check.instructions.add(new InsnNode(ICONST_0));
        check.instructions.add(new InsnNode(IRETURN));
        check.maxStack = 1;
        owner.methods.add(check);

        MethodNode read = new MethodNode(ACC_PUBLIC | ACC_STATIC, "read", "()Z", null, null);
        read.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "flag", "Z"));
        read.instructions.add(new InsnNode(IRETURN));
        read.maxStack = 1;
        owner.methods.add(read);

        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        LabelNode end = new LabelNode();
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, "inverted", "()Z", false));
        clinit.instructions.add(new JumpInsnNode(IFEQ, end));
        clinit.instructions.add(new InsnNode(ICONST_1));
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, "setflag", "(Z)V", false));
        clinit.instructions.add(end);
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxStack = 1;
        owner.methods.add(clinit);

        TransformContext context = TransformerTestSupport.context(owner);
        context.options().closedWorld = true;
        new ZkmControlFieldTransformer().transform(context);
        assertEquals(ICONST_1, clinit.instructions.getFirst().getOpcode());
        assertEquals(1, context.controlFields().get(owner.name + ".flag:Z"));
    }

    private static TransformContext context(boolean unconditionalWrite) {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/Control";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(ACC_PUBLIC | ACC_STATIC, "number", "I", null, null));
        owner.fields.add(new FieldNode(ACC_PUBLIC | ACC_STATIC, "text", "Ljava/lang/String;", null, null));
        owner.methods.add(setter(owner.name, "number", "I", ILOAD));
        owner.methods.add(setter(owner.name, "text", "Ljava/lang/String;", ALOAD));

        MethodNode test = new MethodNode(ACC_STATIC, "guards", "()V", null, null);
        LabelNode second = new LabelNode();
        LabelNode done = new LabelNode();
        test.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "text", "Ljava/lang/String;"));
        test.instructions.add(new JumpInsnNode(IFNULL, second));
        test.instructions.add(new InsnNode(ICONST_1));
        test.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, "setnumber", "(I)V", false));
        test.instructions.add(second);
        test.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "number", "I"));
        test.instructions.add(new JumpInsnNode(IFEQ, done));
        test.instructions.add(new LdcInsnNode("non-default"));
        test.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, "settext", "(Ljava/lang/String;)V", false));
        test.instructions.add(done);
        test.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "number", "I"));
        test.instructions.add(new InsnNode(POP));
        test.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "text", "Ljava/lang/String;"));
        test.instructions.add(new InsnNode(POP));
        if (unconditionalWrite) {
            test.instructions.add(new InsnNode(ICONST_1));
            test.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, "setnumber", "(I)V", false));
        }
        test.instructions.add(new InsnNode(RETURN));
        test.maxStack = 1;
        owner.methods.add(test);

        TransformContext context = TransformerTestSupport.context(owner);
        context.options().closedWorld = true;
        new ZkmControlFieldTransformer().transform(context);
        if (!unconditionalWrite) {
            assertEquals(0, context.controlFields().get(owner.name + ".number:I"));
            assertEquals(ValueResolver.ReferenceConstant.NULL,
                    context.controlFields().get(owner.name + ".text:Ljava/lang/String;"));
        }
        return context;
    }

    private static MethodNode setter(String owner, String field, String descriptor, int load) {
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "set" + field,
                "(" + descriptor + ")V", null, null);
        method.instructions.add(new VarInsnNode(load, 0));
        method.instructions.add(new FieldInsnNode(PUTSTATIC, owner, field, descriptor));
        method.instructions.add(new InsnNode(RETURN));
        method.maxLocals = 1;
        method.maxStack = 1;
        return method;
    }
}
