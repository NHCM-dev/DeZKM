package dev.nhcm.transforms;

import dev.nhcm.core.TransformContext;
import dev.nhcm.analysis.PackedKeyAnalysis;
import dev.nhcm.util.ValueResolver;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.IntInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.Map;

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

    @Test
    void resolvesStackValuesAfterPruningAProvenBranchInTheAnalysisCopy() {
        ClassNode owner = owner("test/KeyBranches");
        MethodNode method = new MethodNode(ACC_PUBLIC | ACC_STATIC, "caller", "(I)V", null, null);
        LabelNode alternate = new LabelNode();
        LabelNode joined = new LabelNode();
        method.instructions.add(new VarInsnNode(ILOAD, 0));
        JumpInsnNode branch = new JumpInsnNode(IFLT, alternate);
        method.instructions.add(branch);
        method.instructions.add(new InsnNode(ICONST_1));
        method.instructions.add(new JumpInsnNode(GOTO, joined));
        method.instructions.add(alternate);
        method.instructions.add(new InsnNode(ICONST_2));
        method.instructions.add(joined);
        MethodInsnNode call = new MethodInsnNode(INVOKESTATIC, "test/Target", "accept", "(I)V", false);
        method.instructions.add(call);
        method.instructions.add(new InsnNode(RETURN));
        method.maxLocals = 1;
        method.maxStack = 1;
        owner.methods.add(method);
        TransformContext context = TransformerTestSupport.context(owner);

        var normal = ValueResolver.analyzeNumericStack(context, owner.name, method);
        var pruned = ValueResolver.analyzeNumericStackOnProvenPaths(context, owner.name, method, Map.of(0, 0));
        assertNull(ValueResolver.numericStackValue(normal.get(call), 0));
        assertEquals(1, ValueResolver.numericStackValue(pruned.get(call), 0));
        assertEquals(IFLT, branch.getOpcode());
        assertEquals(9, method.instructions.size());
    }

    @Test
    void propagatesPackedKeyFragmentsThroughAnIntermediateMpcMethod() {
        ClassNode owner = owner("test/PackedKey");
        owner.fields.add(new FieldNode(ACC_STATIC, "seed", "J", null, null));
        MethodNode entry = new MethodNode(ACC_STATIC, "entry", "()V", null, null);
        entry.instructions.add(new LdcInsnNode(21L));
        entry.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, "forward", "(J)V", false));
        entry.instructions.add(new InsnNode(RETURN));
        entry.maxStack = 2;
        owner.methods.add(entry);

        MethodNode forward = new MethodNode(ACC_STATIC, "forward", "(J)V", null, null);
        forward.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "seed", "J"));
        forward.instructions.add(new VarInsnNode(LLOAD, 0));
        forward.instructions.add(new InsnNode(LXOR));
        forward.instructions.add(new VarInsnNode(LSTORE, 0));
        forward.instructions.add(new InsnNode(ICONST_1));
        forward.instructions.add(new VarInsnNode(LLOAD, 0));
        forward.instructions.add(new InsnNode(L2I));
        forward.instructions.add(new MethodInsnNode(INVOKESTATIC, owner.name, "packed", "(II)V", false));
        forward.instructions.add(new InsnNode(RETURN));
        forward.maxLocals = 2;
        forward.maxStack = 4;
        owner.methods.add(forward);

        MethodNode packed = new MethodNode(ACC_STATIC, "packed", "(II)V", null, null);
        packed.instructions.add(new VarInsnNode(ILOAD, 0));
        packed.instructions.add(new InsnNode(I2L));
        packed.instructions.add(new IntInsnNode(BIPUSH, 32));
        packed.instructions.add(new InsnNode(LSHL));
        packed.instructions.add(new VarInsnNode(ILOAD, 1));
        packed.instructions.add(new InsnNode(I2L));
        packed.instructions.add(new InsnNode(LOR));
        packed.instructions.add(new FieldInsnNode(GETSTATIC, owner.name, "seed", "J"));
        packed.instructions.add(new InsnNode(LXOR));
        packed.instructions.add(new VarInsnNode(LSTORE, 2));
        packed.instructions.add(new InsnNode(RETURN));
        packed.maxLocals = 4;
        packed.maxStack = 4;
        owner.methods.add(packed);

        TransformContext context = TransformerTestSupport.context(owner);
        context.markZkmArtifactField(owner.name, "seed", "J");
        context.knownValues().putStatic(owner.name, "seed", "J", 10L);
        assertEquals(Map.of(0, 1, 1, 31), PackedKeyAnalysis.analyze(context).get(packed));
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
