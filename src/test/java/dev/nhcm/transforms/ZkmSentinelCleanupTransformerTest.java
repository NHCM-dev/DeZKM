package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Handle;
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

class ZkmSentinelCleanupTransformerTest implements Opcodes {
    private static final String STRING = "Ljava/lang/String;";

    @Test
    void removesADeadSentinelAndKeepsTheEvaluationOfSetterArguments() {
        ClassNode holder = holder();
        ClassNode caller = owner("test/Caller");
        MethodNode use = new MethodNode(ACC_STATIC, "run", "()V", null, null);
        use.maxStack = 1;
        use.instructions.add(new MethodInsnNode(INVOKESTATIC, "test/Effects", "argument", "()" + STRING, false));
        use.instructions.add(new MethodInsnNode(INVOKESTATIC, holder.name, "write", "(" + STRING + ")V", false));
        use.instructions.add(new InsnNode(RETURN));
        caller.methods.add(use);

        run(holder, caller);

        assertTrue(holder.fields.isEmpty());
        assertTrue(holder.methods.isEmpty());
        assertTrue(use.instructions.getFirst() instanceof MethodInsnNode call && call.owner.equals("test/Effects"));
        assertEquals(POP, use.instructions.get(1).getOpcode());
        assertTrue(BytecodeValidator.validate(caller).isEmpty());
    }

    @Test
    void retainsAccessorsAndFieldsUsedThroughMethodHandles() {
        ClassNode holder = holder();
        ClassNode caller = owner("test/HandleUser");
        MethodNode use = new MethodNode(ACC_STATIC, "get", "()Ljava/lang/invoke/MethodHandle;", null, null);
        use.maxStack = 1;
        use.instructions.add(new LdcInsnNode(new Handle(H_INVOKESTATIC, holder.name, "read", "()" + STRING, false)));
        use.instructions.add(new InsnNode(ARETURN));
        caller.methods.add(use);

        run(holder, caller);

        assertEquals(1, holder.fields.size());
        assertEquals(2, holder.methods.size());
        assertTrue(BytecodeValidator.validate(holder).isEmpty());
    }

    private static void run(ClassNode... owners) {
        var context = TransformerTestSupport.context(owners);
        context.options().closedWorld = true;
        new ZkmSentinelCleanupTransformer().transform(context);
    }

    private static ClassNode holder() {
        ClassNode owner = owner("test/Sentinel");
        owner.fields.add(new FieldNode(ACC_PUBLIC | ACC_STATIC, "value", STRING, null, null));
        MethodNode read = new MethodNode(ACC_PUBLIC | ACC_STATIC, "read", "()" + STRING, null, null);
        read.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "value", STRING));
        read.instructions.add(new InsnNode(ARETURN));
        read.maxStack = 1;
        owner.methods.add(read);
        MethodNode write = new MethodNode(ACC_PUBLIC | ACC_STATIC, "write", "(" + STRING + ")V", null, null);
        write.instructions.add(new VarInsnNode(ALOAD, 0));
        write.instructions.add(new FieldInsnNode(PUTSTATIC, owner.name, "value", STRING));
        write.instructions.add(new InsnNode(RETURN));
        write.maxLocals = write.maxStack = 1;
        owner.methods.add(write);
        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        LabelNode done = new LabelNode();
        clinit.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "value", STRING));
        clinit.instructions.add(new JumpInsnNode(IFNULL, done));
        clinit.instructions.add(new LdcInsnNode("unreachable"));
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, write.name, write.desc, false));
        clinit.instructions.add(done);
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxStack = 1;
        owner.methods.add(clinit);
        return owner;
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
