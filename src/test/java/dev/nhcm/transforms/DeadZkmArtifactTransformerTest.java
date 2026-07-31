package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.IntInsnNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

class DeadZkmArtifactTransformerTest implements Opcodes {
    @Test
    void retainsAnUnreferencedMethodThatOnlySharesAZkmLikeDescriptor() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/BusinessMath";
        owner.superName = "java/lang/Object";

        MethodNode method = new MethodNode(ACC_PRIVATE | ACC_STATIC, "combine", "(JJ)I", null, null);
        method.instructions.add(new VarInsnNode(LLOAD, 0));
        method.instructions.add(new VarInsnNode(LLOAD, 2));
        method.instructions.add(new InsnNode(LADD));
        method.instructions.add(new InsnNode(L2I));
        method.instructions.add(new InsnNode(IRETURN));
        method.maxLocals = 4;
        method.maxStack = 4;
        owner.methods.add(method);

        TransformContext context = TransformerTestSupport.context(owner);
        assertEquals(0, new DeadZkmArtifactTransformer().transform(context));
        assertTrue(owner.methods.contains(method));
    }

    @Test
    void removesPureInitializersOfDeadRebuiltArtifactFields() {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = ACC_PUBLIC;
        owner.name = "test/RebuiltArtifacts";
        owner.superName = "java/lang/Object";
        owner.fields.add(new FieldNode(
                ACC_PRIVATE | ACC_STATIC, "cache", "Ljava/util/Map;", null, null));
        owner.fields.add(new FieldNode(
                ACC_PRIVATE | ACC_STATIC, "longs", "[J", null, null));

        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        clinit.instructions.add(new TypeInsnNode(NEW, "java/util/HashMap"));
        clinit.instructions.add(new InsnNode(DUP));
        clinit.instructions.add(new IntInsnNode(BIPUSH, 13));
        clinit.instructions.add(new MethodInsnNode(
                INVOKESPECIAL, "java/util/HashMap", "<init>", "(I)V", false));
        clinit.instructions.add(new FieldInsnNode(
                PUTSTATIC, owner.name, "cache", "Ljava/util/Map;"));
        clinit.instructions.add(new InsnNode(ICONST_2));
        clinit.instructions.add(new IntInsnNode(NEWARRAY, T_LONG));
        clinit.instructions.add(new InsnNode(DUP));
        clinit.instructions.add(new InsnNode(ICONST_0));
        clinit.instructions.add(new LdcInsnNode(10L));
        clinit.instructions.add(new InsnNode(LASTORE));
        clinit.instructions.add(new InsnNode(DUP));
        clinit.instructions.add(new InsnNode(ICONST_1));
        clinit.instructions.add(new LdcInsnNode(20L));
        clinit.instructions.add(new InsnNode(LASTORE));
        clinit.instructions.add(new FieldInsnNode(
                PUTSTATIC, owner.name, "longs", "[J"));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxStack = 6;
        owner.methods.add(clinit);

        TransformContext context = TransformerTestSupport.context(owner);
        context.markZkmArtifactField(owner.name, "cache", "Ljava/util/Map;");
        context.markZkmArtifactField(owner.name, "longs", "[J");
        context.markStaticPoolsRebuilt(owner.name);

        assertTrue(new DeadZkmArtifactTransformer().transform(context) >= 4);
        assertTrue(owner.fields.isEmpty());
        assertFalse(hasOpcode(clinit, NEW));
        assertFalse(hasOpcode(clinit, NEWARRAY));
        assertEquals(1, clinit.instructions.size());
        assertTrue(BytecodeValidator.validate(owner).isEmpty());
    }

    private static boolean hasOpcode(MethodNode method, int opcode) {
        for (AbstractInsnNode instruction : method.instructions.toArray()) {
            if (instruction.getOpcode() == opcode) {
                return true;
            }
        }
        return false;
    }
}
