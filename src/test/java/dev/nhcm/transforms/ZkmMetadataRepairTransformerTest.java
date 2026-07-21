package dev.nhcm.transforms;

import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Handle;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ZkmMetadataRepairTransformerTest implements Opcodes {
    @Test
    void restoresStrippedEnumMetadata() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC | ACC_FINAL | ACC_SUPER;
        owner.name = "test/Mode";
        owner.superName = "java/lang/Enum";
        FieldNode constant = new FieldNode(ACC_PUBLIC | ACC_STATIC | ACC_FINAL,
                "NONE", "Ltest/Mode;", null, null);
        FieldNode valuesField = new FieldNode(ACC_PRIVATE | ACC_STATIC | ACC_FINAL,
                "values", "[Ltest/Mode;", null, null);
        owner.fields.add(constant);
        owner.fields.add(valuesField);

        MethodNode constructor = new MethodNode(ACC_PRIVATE, "<init>",
                "(Ljava/lang/String;I)V", null, null);
        constructor.instructions.add(new VarInsnNode(ALOAD, 0));
        constructor.instructions.add(new VarInsnNode(ALOAD, 1));
        constructor.instructions.add(new VarInsnNode(ILOAD, 2));
        constructor.instructions.add(new MethodInsnNode(INVOKESPECIAL,
                "java/lang/Enum", "<init>", "(Ljava/lang/String;I)V", false));
        constructor.instructions.add(new InsnNode(RETURN));
        owner.methods.add(constructor);

        MethodNode values = new MethodNode(ACC_PUBLIC | ACC_STATIC, "values", "()[Ltest/Mode;", null, null);
        values.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "values", "[Ltest/Mode;"));
        values.instructions.add(new MethodInsnNode(INVOKEVIRTUAL,
                "[Ltest/Mode;", "clone", "()Ljava/lang/Object;", false));
        values.instructions.add(new TypeInsnNode(CHECKCAST, "[Ltest/Mode;"));
        values.instructions.add(new InsnNode(ARETURN));
        owner.methods.add(values);

        MethodNode valueOf = new MethodNode(ACC_PUBLIC | ACC_STATIC, "valueOf",
                "(Ljava/lang/String;)Ltest/Mode;", null, null);
        valueOf.instructions.add(new LdcInsnNode(Type.getObjectType(owner.name)));
        valueOf.instructions.add(new VarInsnNode(ALOAD, 0));
        valueOf.instructions.add(new MethodInsnNode(INVOKESTATIC,
                "java/lang/Enum", "valueOf", "(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;", false));
        valueOf.instructions.add(new TypeInsnNode(CHECKCAST, owner.name));
        valueOf.instructions.add(new InsnNode(ARETURN));
        owner.methods.add(valueOf);

        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        clinit.instructions.add(new TypeInsnNode(NEW, owner.name));
        clinit.instructions.add(new InsnNode(DUP));
        clinit.instructions.add(new LdcInsnNode("NONE"));
        clinit.instructions.add(new InsnNode(ICONST_0));
        clinit.instructions.add(new MethodInsnNode(INVOKESPECIAL,
                owner.name, "<init>", "(Ljava/lang/String;I)V", false));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC, owner.name, "NONE", "Ltest/Mode;"));
        clinit.instructions.add(new InsnNode(RETURN));
        owner.methods.add(clinit);

        TransformContext context = TransformerTestSupport.context(owner);
        assertEquals(4, new ZkmMetadataRepairTransformer().transform(context));
        assertNotEquals(0, owner.access & ACC_ENUM);
        assertNotEquals(0, constant.access & ACC_ENUM);
        assertNotEquals(0, valuesField.access & ACC_SYNTHETIC);
        assertEquals("Ljava/lang/Enum<Ltest/Mode;>;", owner.signature);
    }

    @Test
    void restoresLambdaHelperSyntheticFlagFromMetafactoryHandle() {
        ClassNode owner = basicClass("test/Lambdas");
        MethodNode helper = new MethodNode(ACC_PRIVATE | ACC_STATIC,
                "lambda$run$0", "()V", null, null);
        helper.instructions.add(new InsnNode(RETURN));
        owner.methods.add(helper);

        Handle bootstrap = new Handle(H_INVOKESTATIC,
                "java/lang/invoke/LambdaMetafactory", "metafactory",
                "(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/String;Ljava/lang/invoke/MethodType;"
                        + "Ljava/lang/invoke/MethodType;Ljava/lang/invoke/MethodHandle;Ljava/lang/invoke/MethodType;)"
                        + "Ljava/lang/invoke/CallSite;", false);
        Handle implementation = new Handle(H_INVOKESTATIC, owner.name, helper.name, helper.desc, false);
        MethodNode factory = new MethodNode(ACC_PUBLIC | ACC_STATIC, "factory", "()Ljava/lang/Runnable;", null, null);
        factory.instructions.add(new InvokeDynamicInsnNode("run", "()Ljava/lang/Runnable;", bootstrap,
                Type.getMethodType("()V"), implementation, Type.getMethodType("()V")));
        factory.instructions.add(new InsnNode(ARETURN));
        owner.methods.add(factory);

        assertEquals(1, new ZkmMetadataRepairTransformer().transform(TransformerTestSupport.context(owner)));
        assertNotEquals(0, helper.access & ACC_SYNTHETIC);
    }

    @Test
    void infersComparableSignatureFromStructuralBridge() {
        ClassNode owner = basicClass("test/Version");
        owner.interfaces.add("java/lang/Comparable");

        MethodNode typed = new MethodNode(ACC_PUBLIC, "compareTo", "(Ltest/Version;)I", null, null);
        typed.instructions.add(new InsnNode(ICONST_0));
        typed.instructions.add(new InsnNode(IRETURN));
        owner.methods.add(typed);

        MethodNode bridge = new MethodNode(ACC_PUBLIC, "compareTo", "(Ljava/lang/Object;)I", null, null);
        bridge.instructions.add(new VarInsnNode(ALOAD, 0));
        bridge.instructions.add(new VarInsnNode(ALOAD, 1));
        bridge.instructions.add(new TypeInsnNode(CHECKCAST, owner.name));
        bridge.instructions.add(new MethodInsnNode(INVOKEVIRTUAL,
                owner.name, "compareTo", "(Ltest/Version;)I", false));
        bridge.instructions.add(new InsnNode(IRETURN));
        owner.methods.add(bridge);

        assertEquals(2, new ZkmMetadataRepairTransformer().transform(TransformerTestSupport.context(owner)));
        assertEquals("Ljava/lang/Object;Ljava/lang/Comparable<Ltest/Version;>;", owner.signature);
        assertTrue((bridge.access & (ACC_BRIDGE | ACC_SYNTHETIC)) == (ACC_BRIDGE | ACC_SYNTHETIC));
    }

    private static ClassNode basicClass(String name) {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC | ACC_SUPER;
        owner.name = name;
        owner.superName = "java/lang/Object";
        return owner;
    }
}
