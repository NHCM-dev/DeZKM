package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Handle;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.Optional;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

class InvokeDynamicReferenceTransformerTest implements Opcodes {
    @Test
    void resolvesInterfaceKindFromInputAndRuntimeClasses() {
        ClassNode inputInterface = type("test/InputInterface", ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
        ClassNode inputClass = type("test/InputClass", ACC_PUBLIC);
        TransformContext context = TransformerTestSupport.context(inputInterface, inputClass);

        assertEquals(Optional.of(true),
                InvokeDynamicReferenceTransformer.interfaceStatus(context, inputInterface.name));
        assertEquals(Optional.of(false),
                InvokeDynamicReferenceTransformer.interfaceStatus(context, inputClass.name));
        assertEquals(Optional.of(true),
                InvokeDynamicReferenceTransformer.interfaceStatus(context, "java/util/List"));
        assertEquals(Optional.of(false),
                InvokeDynamicReferenceTransformer.interfaceStatus(context, "java/lang/String"));
        assertEquals(Optional.empty(),
                InvokeDynamicReferenceTransformer.interfaceStatus(context, "missing/dependency/Type"));
    }

    @Test
    void insertsReferenceArgumentAndReturnCastsWhenDirectizing() {
        ClassNode owner = type("test/ReferenceAdaptation", ACC_PUBLIC);
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "run",
                "(Ljava/lang/Object;)Ljava/lang/String;", null, null);
        method.instructions.add(new VarInsnNode(ALOAD, 0));
        method.instructions.add(new LdcInsnNode(1L));
        method.instructions.add(new LdcInsnNode(2L));
        InvokeDynamicInsnNode indy = new InvokeDynamicInsnNode("call",
                "(Ljava/lang/Object;JJ)Ljava/lang/String;", bootstrap());
        method.instructions.add(indy);
        method.instructions.add(new InsnNode(ARETURN));
        method.maxLocals = 1;
        method.maxStack = 5;
        owner.methods.add(method);

        assertTrue(InvokeDynamicReferenceTransformer.rewriteMethodForTest(
                method, indy, "java/lang/String", "asObject",
                "()Ljava/lang/Object;", INVOKEVIRTUAL, false));

        assertEquals(0, count(method, InvokeDynamicInsnNode.class));
        assertEquals(2, count(method, TypeInsnNode.class));
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    @Test
    void rejectsPrimitiveMethodHandleAdaptation() {
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "run", "(I)I", null, null);
        method.instructions.add(new VarInsnNode(ILOAD, 0));
        method.instructions.add(new LdcInsnNode(1L));
        method.instructions.add(new LdcInsnNode(2L));
        InvokeDynamicInsnNode indy = new InvokeDynamicInsnNode("call", "(IJJ)I", bootstrap());
        method.instructions.add(indy);
        method.instructions.add(new InsnNode(IRETURN));
        method.maxLocals = 1;
        method.maxStack = 5;

        assertFalse(InvokeDynamicReferenceTransformer.rewriteMethodForTest(
                method, indy, "test/Target", "call", "(J)I", INVOKESTATIC, false));
        assertEquals(1, count(method, InvokeDynamicInsnNode.class));
    }

    private static Handle bootstrap() {
        return new Handle(H_INVOKESTATIC, "test/Bootstrap", "bootstrap",
                "(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/String;"
                        + "Ljava/lang/invoke/MethodType;)Ljava/lang/invoke/CallSite;", false);
    }

    private static int count(MethodNode method, Class<?> type) {
        int result = 0;
        for (org.objectweb.asm.tree.AbstractInsnNode insn : method.instructions.toArray()) {
            if (type.isInstance(insn)) {
                result++;
            }
        }
        return result;
    }

    private static ClassNode type(String name, int access) {
        ClassNode node = new ClassNode();
        node.version = V1_8;
        node.access = access;
        node.name = name;
        node.superName = "java/lang/Object";
        return node;
    }
}
