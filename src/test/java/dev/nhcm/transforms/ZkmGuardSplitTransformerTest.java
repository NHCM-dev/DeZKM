package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Handle;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.Arrays;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ZkmGuardSplitTransformerTest implements Opcodes {
    @Test
    void bothGuardPathsShareTheOriginalLambdaSite() {
        ClassNode owner = new ClassNode();
        owner.name = "test/SharedGuardLambda";
        owner.superName = "java/lang/Object";
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.fields.add(new FieldNode(ACC_STATIC, "guard", "Ljava/lang/String;", null, null));
        MethodNode work = new MethodNode(ACC_STATIC, "work", "()V", null, null);
        work.instructions.add(new InsnNode(RETURN));
        owner.methods.add(work);

        MethodNode build = new MethodNode(ACC_PUBLIC | ACC_STATIC, "build", "()Ljava/lang/Runnable;", null, null);
        build.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "guard", "Ljava/lang/String;"));
        build.instructions.add(new VarInsnNode(ASTORE, 0));
        for (int i = 0; i < 2; i++) {
            LabelNode skip = new LabelNode();
            build.instructions.add(new VarInsnNode(ALOAD, 0));
            build.instructions.add(new JumpInsnNode(IFNULL, skip));
            build.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, "work", "()V", false));
            build.instructions.add(skip);
        }
        Handle bootstrap = new Handle(H_INVOKESTATIC, "java/lang/invoke/LambdaMetafactory", "metafactory",
                "(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/String;Ljava/lang/invoke/MethodType;"
                        + "Ljava/lang/invoke/MethodType;Ljava/lang/invoke/MethodHandle;Ljava/lang/invoke/MethodType;)"
                        + "Ljava/lang/invoke/CallSite;", false);
        build.instructions.add(new InvokeDynamicInsnNode("run", "()Ljava/lang/Runnable;", bootstrap,
                Type.getMethodType("()V"), new Handle(H_INVOKESTATIC, owner.name, work.name, work.desc, false),
                Type.getMethodType("()V")));
        build.instructions.add(new InsnNode(ARETURN));
        build.maxLocals = 1;
        build.maxStack = 1;
        owner.methods.add(build);

        assertEquals(1, new ZkmGuardSplitTransformer().transform(TransformerTestSupport.context(owner)));
        MethodNode wrapper = owner.methods.get(2);
        assertEquals(1, Arrays.stream(wrapper.instructions.toArray()).filter(InvokeDynamicInsnNode.class::isInstance).count());
        assertEquals(2, Arrays.stream(owner.methods.get(1).instructions.toArray())
                .filter(insn -> insn instanceof MethodInsnNode call && call.name.equals(wrapper.name)).count());
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }
}
