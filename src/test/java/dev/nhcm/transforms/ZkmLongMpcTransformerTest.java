package dev.nhcm.transforms;

import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

class ZkmLongMpcTransformerTest implements Opcodes {
    @Test
    void interpretsMpcFieldsThroughASanitizedParentHierarchy() {
        ClassNode decrypter = decrypterInterface();
        ClassNode implementation = decrypterImplementation();
        ClassNode factory = statefulFactory();
        ClassNode parent = target("test/MpcParent", "java/lang/Object", "parentValue", true);
        ClassNode child = target("test/MpcChild", "test/MpcParent", "childValue", false);
        TransformContext context = TransformerTestSupport.context(
                child, parent, factory, implementation, decrypter);
        context.options().executeIsolatedCode = false;

        assertEquals(2, new ZkmLongMpcTransformer().transform(context));
        assertEquals(101L, context.knownValues()
                .getStatic("test/MpcParent", "parentValue", "J").orElseThrow());
        assertEquals(102L, context.knownValues()
                .getStatic("test/MpcChild", "childValue", "J").orElseThrow());
    }

    @Test
    void preservesNullMpcContextArguments() {
        ClassNode decrypter = decrypterInterface();
        ClassNode implementation = decrypterImplementation();
        ClassNode factory = statefulFactory();
        ClassNode target = nullContextTarget();
        TransformContext context = TransformerTestSupport.context(
                target, factory, implementation, decrypter);
        context.options().executeIsolatedCode = false;

        assertEquals(1, new ZkmLongMpcTransformer().transform(context));
        assertEquals(101L, context.knownValues()
                .getStatic("test/NullMpcTarget", "value", "J").orElseThrow());
    }

    @Test
    void isolatesFactoryStateBetweenUnrelatedTargetHierarchies() {
        ClassNode decrypter = decrypterInterface();
        ClassNode implementation = decrypterImplementation();
        ClassNode factory = statefulFactory();
        ClassNode first = target("test/FirstMpcTarget", "java/lang/Object", "value", false);
        ClassNode second = target("test/SecondMpcTarget", "java/lang/Object", "value", false);
        TransformContext context = TransformerTestSupport.context(
                first, second, factory, implementation, decrypter);
        context.options().executeIsolatedCode = false;

        assertEquals(2, new ZkmLongMpcTransformer().transform(context));
        assertEquals(101L, context.knownValues()
                .getStatic("test/FirstMpcTarget", "value", "J").orElseThrow());
        assertEquals(101L, context.knownValues()
                .getStatic("test/SecondMpcTarget", "value", "J").orElseThrow());
    }

    @Test
    void preservesMpcStateFromAParentLocalKey() {
        ClassNode decrypter = decrypterInterface();
        ClassNode implementation = decrypterImplementation();
        ClassNode factory = statefulFactory();
        ClassNode parent = localKeyTarget("test/LocalMpcParent", "java/lang/Object");
        ClassNode child = target("test/LocalMpcChild", parent.name, "value", false);
        TransformContext context = TransformerTestSupport.context(
                child, parent, factory, implementation, decrypter);
        context.options().executeIsolatedCode = false;

        assertEquals(2, new ZkmLongMpcTransformer().transform(context));
        assertEquals(102L, context.knownValues()
                .getStatic(child.name, "value", "J").orElseThrow());
        MethodNode clinit = parent.methods.get(0);
        assertFalse(hasCall(clinit, "test/MpcFactory", "create"));
        assertEquals(101L, firstLongConstant(clinit));
    }

    @Test
    void leavesMpcCallsThatReadRuntimeStateInStaticMode() {
        ClassNode factory = statefulFactory();
        MethodNode create = factory.methods.get(0);
        create.instructions.insert(new InsnNode(POP2));
        create.instructions.insert(new MethodInsnNode(INVOKESTATIC, "java/lang/System", "nanoTime", "()J", false));
        ClassNode target = nullContextTarget();
        TransformContext context = TransformerTestSupport.context(
                target, factory, decrypterImplementation(), decrypterInterface());
        context.options().executeIsolatedCode = false;

        assertEquals(0, new ZkmLongMpcTransformer().transform(context));
        assertTrue(context.knownValues().getStatic(target.name, "value", "J").isEmpty());
        assertTrue(hasCall(target.methods.get(0), factory.name, "create"));
    }

    private static ClassNode decrypterInterface() {
        ClassNode owner = base("test/MpcDecrypter", "java/lang/Object", ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
        owner.methods.add(new MethodNode(ACC_PUBLIC | ACC_ABSTRACT, "decrypt", "(J)J", null, null));
        return owner;
    }

    private static ClassNode decrypterImplementation() {
        ClassNode owner = base("test/MpcDecrypterImpl", "java/lang/Object", ACC_PUBLIC);
        owner.interfaces.add("test/MpcDecrypter");
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_FINAL, "state", "I", null, null));

        MethodNode constructor = new MethodNode(ACC_PUBLIC, "<init>", "(I)V", null, null);
        constructor.instructions.add(new VarInsnNode(ALOAD, 0));
        constructor.instructions.add(new MethodInsnNode(INVOKESPECIAL, "java/lang/Object", "<init>", "()V", false));
        constructor.instructions.add(new VarInsnNode(ALOAD, 0));
        constructor.instructions.add(new VarInsnNode(ILOAD, 1));
        constructor.instructions.add(new FieldInsnNode(PUTFIELD, owner.name, "state", "I"));
        constructor.instructions.add(new InsnNode(RETURN));
        constructor.maxLocals = 2;
        constructor.maxStack = 2;
        owner.methods.add(constructor);

        MethodNode decrypt = new MethodNode(ACC_PUBLIC, "decrypt", "(J)J", null, null);
        decrypt.instructions.add(new VarInsnNode(LLOAD, 1));
        decrypt.instructions.add(new VarInsnNode(ALOAD, 0));
        decrypt.instructions.add(new FieldInsnNode(GETFIELD, owner.name, "state", "I"));
        decrypt.instructions.add(new InsnNode(I2L));
        decrypt.instructions.add(new InsnNode(LADD));
        decrypt.instructions.add(new InsnNode(LRETURN));
        decrypt.maxLocals = 3;
        decrypt.maxStack = 4;
        owner.methods.add(decrypt);
        return owner;
    }

    private static ClassNode statefulFactory() {
        ClassNode owner = base("test/MpcFactory", "java/lang/Object", ACC_PUBLIC);
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC, "state", "I", null, null));
        MethodNode create = new MethodNode(ACC_PUBLIC | ACC_STATIC, "create",
                "(JJLjava/lang/Object;)Ltest/MpcDecrypter;", null, null);
        create.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "state", "I"));
        create.instructions.add(new InsnNode(ICONST_1));
        create.instructions.add(new InsnNode(IADD));
        create.instructions.add(new FieldInsnNode(PUTSTATIC, owner.name, "state", "I"));
        create.instructions.add(new TypeInsnNode(NEW, "test/MpcDecrypterImpl"));
        create.instructions.add(new InsnNode(DUP));
        create.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "state", "I"));
        create.instructions.add(new MethodInsnNode(INVOKESPECIAL, "test/MpcDecrypterImpl", "<init>", "(I)V", false));
        create.instructions.add(new InsnNode(ARETURN));
        create.maxLocals = 5;
        create.maxStack = 3;
        owner.methods.add(create);
        return owner;
    }

    private static ClassNode target(String name, String parent, String fieldName, boolean failingBusinessCall) {
        ClassNode owner = base(name, parent, ACC_PUBLIC);
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC | ACC_FINAL, fieldName, "J", null, null));
        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        if (failingBusinessCall) {
            clinit.instructions.add(new MethodInsnNode(INVOKESTATIC, "missing/BusinessDependency",
                    "initialize", "()V", false));
        }
        clinit.instructions.add(new LdcInsnNode(1L));
        clinit.instructions.add(new LdcInsnNode(2L));
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC, "java/lang/invoke/MethodHandles",
                "lookup", "()Ljava/lang/invoke/MethodHandles$Lookup;", false));
        clinit.instructions.add(new MethodInsnNode(INVOKEVIRTUAL, "java/lang/invoke/MethodHandles$Lookup",
                "lookupClass", "()Ljava/lang/Class;", false));
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC, "test/MpcFactory", "create",
                "(JJLjava/lang/Object;)Ltest/MpcDecrypter;", false));
        clinit.instructions.add(new LdcInsnNode(100L));
        clinit.instructions.add(new MethodInsnNode(INVOKEINTERFACE, "test/MpcDecrypter",
                "decrypt", "(J)J", true));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC, name, fieldName, "J"));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxLocals = 0;
        clinit.maxStack = 5;
        owner.methods.add(clinit);
        return owner;
    }

    private static ClassNode nullContextTarget() {
        ClassNode owner = base("test/NullMpcTarget", "java/lang/Object", ACC_PUBLIC);
        owner.fields.add(new FieldNode(ACC_PRIVATE | ACC_STATIC | ACC_FINAL, "value", "J", null, null));
        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        clinit.instructions.add(new LdcInsnNode(1L));
        clinit.instructions.add(new LdcInsnNode(2L));
        clinit.instructions.add(new InsnNode(ACONST_NULL));
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC, "test/MpcFactory", "create",
                "(JJLjava/lang/Object;)Ltest/MpcDecrypter;", false));
        clinit.instructions.add(new LdcInsnNode(100L));
        clinit.instructions.add(new MethodInsnNode(INVOKEINTERFACE, "test/MpcDecrypter",
                "decrypt", "(J)J", true));
        clinit.instructions.add(new FieldInsnNode(PUTSTATIC, owner.name, "value", "J"));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxLocals = 0;
        clinit.maxStack = 5;
        owner.methods.add(clinit);
        return owner;
    }

    private static ClassNode localKeyTarget(String name, String parent) {
        ClassNode owner = base(name, parent, ACC_PUBLIC);
        MethodNode clinit = new MethodNode(ACC_STATIC, "<clinit>", "()V", null, null);
        clinit.instructions.add(new LdcInsnNode(1L));
        clinit.instructions.add(new LdcInsnNode(2L));
        clinit.instructions.add(new InsnNode(ACONST_NULL));
        clinit.instructions.add(new MethodInsnNode(INVOKESTATIC, "test/MpcFactory", "create",
                "(JJLjava/lang/Object;)Ltest/MpcDecrypter;", false));
        clinit.instructions.add(new LdcInsnNode(100L));
        clinit.instructions.add(new MethodInsnNode(INVOKEINTERFACE, "test/MpcDecrypter",
                "decrypt", "(J)J", true));
        clinit.instructions.add(new VarInsnNode(LSTORE, 2));
        clinit.instructions.add(new InsnNode(RETURN));
        clinit.maxLocals = 4;
        clinit.maxStack = 5;
        owner.methods.add(clinit);
        return owner;
    }

    private static boolean hasCall(MethodNode method, String owner, String name) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof MethodInsnNode call
                    && call.owner.equals(owner)
                    && call.name.equals(name)) {
                return true;
            }
        }
        return false;
    }

    private static long firstLongConstant(MethodNode method) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof LdcInsnNode ldc && ldc.cst instanceof Long value) {
                return value;
            }
        }
        throw new AssertionError("No long constant");
    }

    private static ClassNode base(String name, String parent, int access) {
        ClassNode owner = new ClassNode();
        owner.version = V1_8;
        owner.access = access;
        owner.name = name;
        owner.superName = parent;
        return owner;
    }
}
