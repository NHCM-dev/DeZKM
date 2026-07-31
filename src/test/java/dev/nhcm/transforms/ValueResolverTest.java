package dev.nhcm.transforms;

import dev.nhcm.core.TransformContext;
import dev.nhcm.util.ValueResolver;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.IntInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNull;

class ValueResolverTest implements Opcodes {
    @Test
    void rejectsAConstantStoreThatDoesNotDominateAParameterLoad() {
        ClassNode owner = owner("test/ConditionalArgument");
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "caller", "(II)V", null, null);
        LabelNode merge = new LabelNode();
        method.instructions.add(new VarInsnNode(ILOAD, 1));
        method.instructions.add(new JumpInsnNode(IFEQ, merge));
        method.instructions.add(new IntInsnNode(BIPUSH, 7));
        method.instructions.add(new VarInsnNode(ISTORE, 0));
        method.instructions.add(merge);
        method.instructions.add(new VarInsnNode(ILOAD, 0));
        MethodInsnNode call = new MethodInsnNode(INVOKESTATIC, "test/Target", "accept", "(I)V", false);
        method.instructions.add(call);
        method.instructions.add(new InsnNode(RETURN));
        method.maxLocals = 2;
        method.maxStack = 1;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        assertNull(ValueResolver.collectArguments(context, method, call, new Type[]{Type.INT_TYPE}));
    }

    @Test
    void resolvesADominatingLocalConstant() {
        ClassNode owner = owner("test/DominatingArgument");
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "caller", "()V", null, null);
        method.instructions.add(new IntInsnNode(BIPUSH, 7));
        method.instructions.add(new VarInsnNode(ISTORE, 0));
        method.instructions.add(new VarInsnNode(ILOAD, 0));
        MethodInsnNode call = new MethodInsnNode(INVOKESTATIC, "test/Target", "accept", "(I)V", false);
        method.instructions.add(call);
        method.instructions.add(new InsnNode(RETURN));
        method.maxLocals = 1;
        method.maxStack = 1;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        ValueResolver.Arguments arguments =
                ValueResolver.collectArguments(context, method, call, new Type[]{Type.INT_TYPE});

        assertEquals(7, arguments.values()[0]);
    }

    @Test
    void resolvesAConstantLongAfterAnEarlierLoadOfTheSameSlot() {
        ClassNode owner = owner("test/RepeatedLongLoad");
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "caller", "()V", null, null);
        method.instructions.add(new LdcInsnNode(91L));
        method.instructions.add(new VarInsnNode(LSTORE, 0));
        method.instructions.add(new VarInsnNode(LLOAD, 0));
        method.instructions.add(new InsnNode(POP2));
        method.instructions.add(new VarInsnNode(LLOAD, 0));
        MethodInsnNode call = new MethodInsnNode(
                INVOKESTATIC, "test/Target", "accept", "(J)V", false);
        method.instructions.add(call);
        method.instructions.add(new InsnNode(RETURN));
        method.maxLocals = 2;
        method.maxStack = 2;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        ValueResolver.Arguments arguments =
                ValueResolver.collectArguments(context, method, call, new Type[]{Type.LONG_TYPE});

        assertEquals(91L, arguments.values()[0]);
    }

    private static ClassNode owner(String name) {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = name;
        owner.superName = "java/lang/Object";
        return owner;
    }
}
