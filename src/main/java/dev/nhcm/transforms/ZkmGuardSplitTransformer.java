package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FrameNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LineNumberNode;
import org.objectweb.asm.tree.LookupSwitchInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;
import org.objectweb.asm.tree.VarInsnNode;
import org.objectweb.asm.tree.analysis.Analyzer;
import org.objectweb.asm.tree.analysis.AnalyzerException;
import org.objectweb.asm.tree.analysis.BasicInterpreter;
import org.objectweb.asm.tree.analysis.Frame;
import org.objectweb.asm.tree.analysis.SourceInterpreter;

import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/** Splits repeated tests of a captured reference while preserving both runtime states. */
public final class ZkmGuardSplitTransformer implements Transformer, Opcodes {
    private static final int MAX_INSTRUCTIONS = 1_200;

    @Override
    public String name() {
        return "zkm-guard-split";
    }

    @Override
    public int transform(TransformContext context) {
        int methods = 0;
        int guards = 0;
        for (JarClass jarClass : context.classes()) {
            ClassNode owner = jarClass.node();
            int originalMethods = owner.methods.size();
            for (int index = 0; index < originalMethods; index++) {
                MethodNode method = owner.methods.get(index);
                if (context.isMethodExcluded(owner, method) || method.name.startsWith("<")
                        || method.instructions.size() > MAX_INSTRUCTIONS
                        || method.tryCatchBlocks != null && !method.tryCatchBlocks.isEmpty()
                        || hasLocalTypeAnnotations(method)) {
                    continue;
                }
                Candidate candidate = findCandidate(context, owner.name, method);
                if (candidate == null) {
                    continue;
                }
                Split split = split(method, candidate);
                List<MethodNode> helpers = preserveDynamicSites(owner, split);
                if (helpers != null && BytecodeValidator.validateMethod(owner, split.method).isEmpty()) {
                    owner.methods.set(index, split.method);
                    owner.methods.addAll(helpers);
                    methods++;
                    guards += candidate.tests * 2;
                }
            }
        }
        if (methods != 0 && context.options().verbose) {
            context.note("ZKM guard splitting: specialized " + methods + " methods and folded "
                    + guards + " repeated reference tests across their two paths.");
        }
        return methods;
    }

    private static Candidate findCandidate(TransformContext context, String owner, MethodNode method) {
        var testCounts = new HashMap<Integer, Integer>();
        for (AbstractInsnNode instruction : method.instructions) {
            if (instruction instanceof VarInsnNode load && load.getOpcode() == ALOAD
                    && isNullBranch(load.getNext())) {
                testCounts.merge(load.var, 1, Integer::sum);
            }
        }
        if (testCounts.values().stream().noneMatch(count -> count >= 2)) {
            return null;
        }
        AbstractInsnNode[] code = method.instructions.toArray();
        Map<AbstractInsnNode, Integer> positions = new IdentityHashMap<>();
        for (int i = 0; i < code.length; i++) {
            positions.put(code[i], i);
        }
        try {
            var sources = new Analyzer<>(new SourceInterpreter()).analyze(owner, method);
            var frames = new Analyzer<>(new BasicInterpreter()).analyze(owner, method);
            Candidate best = null;
            for (int i = 0; i + 1 < code.length; i++) {
                AbstractInsnNode instruction = code[i];
                if (instruction instanceof JumpInsnNode || instruction instanceof LookupSwitchInsnNode
                        || instruction instanceof TableSwitchInsnNode || instruction.getOpcode() == ATHROW
                        || instruction.getOpcode() >= IRETURN && instruction.getOpcode() <= RETURN) {
                    break;
                }
                if (!(instruction instanceof VarInsnNode store) || store.getOpcode() != ASTORE
                        || testCounts.getOrDefault(store.var, 0) < 2
                        || frames[i + 1] == null || frames[i + 1].getStackSize() != 0
                        || !fromStaticReference(context, sources[i])
                        || !isolatedSuffix(code, positions, i, store.var)) {
                    continue;
                }
                int tests = 0;
                for (int j = i + 1; j < code.length; j++) {
                    if (code[j] instanceof VarInsnNode load && load.getOpcode() == ALOAD
                            && load.var == store.var && isNullBranch(load.getNext())) {
                        tests++;
                    }
                }
                if (tests >= 2 && (best == null || tests > best.tests)) {
                    best = new Candidate(i, store.var, tests);
                }
            }
            return best;
        } catch (AnalyzerException | RuntimeException ignored) {
            return null;
        }
    }

    private static boolean fromStaticReference(TransformContext context,
                                                Frame<org.objectweb.asm.tree.analysis.SourceValue> frame) {
        if (frame == null || frame.getStackSize() == 0) {
            return false;
        }
        var sources = frame.getStack(frame.getStackSize() - 1).insns;
        return sources.size() == 1 && sources.iterator().next() instanceof FieldInsnNode field
                && field.getOpcode() == GETSTATIC && (field.desc.startsWith("L") || field.desc.startsWith("["))
                && !context.isFieldExcluded(field.owner, field.name, field.desc);
    }

    private static boolean isolatedSuffix(AbstractInsnNode[] code, Map<AbstractInsnNode, Integer> positions,
                                          int start, int guardLocal) {
        for (int i = start + 1; i < code.length; i++) {
            AbstractInsnNode instruction = code[i];
            if (instruction.getOpcode() == JSR || instruction.getOpcode() == RET
                    || instruction instanceof org.objectweb.asm.tree.IincInsnNode increment
                        && increment.var == guardLocal
                    || instruction instanceof VarInsnNode local && overwrites(local, guardLocal)) {
                return false;
            }
            if (instruction instanceof JumpInsnNode jump && positions.get(jump.label) <= start
                    || instruction instanceof LookupSwitchInsnNode lookup
                        && (positions.get(lookup.dflt) <= start
                            || lookup.labels.stream().anyMatch(label -> positions.get(label) <= start))
                    || instruction instanceof TableSwitchInsnNode table
                        && (positions.get(table.dflt) <= start
                            || table.labels.stream().anyMatch(label -> positions.get(label) <= start))) {
                return false;
            }
        }
        return true;
    }

    private static boolean overwrites(VarInsnNode instruction, int local) {
        int opcode = instruction.getOpcode();
        return opcode >= ISTORE && opcode <= ASTORE && (instruction.var == local
                || (opcode == LSTORE || opcode == DSTORE) && instruction.var + 1 == local);
    }

    private static Split split(MethodNode original, Candidate candidate) {
        MethodNode copy = new MethodNode(ASM9, original.access, original.name, original.desc, original.signature,
                original.exceptions == null ? null : original.exceptions.toArray(String[]::new));
        original.accept(copy);
        AbstractInsnNode[] code = copy.instructions.toArray();
        Map<InvokeDynamicInsnNode, InvokeDynamicInsnNode> nullSites = new LinkedHashMap<>();
        Map<InvokeDynamicInsnNode, InvokeDynamicInsnNode> nonNullSites = new LinkedHashMap<>();
        InsnList nullPath = specialize(code, candidate, false, nullSites);
        InsnList nonNullPath = specialize(code, candidate, true, nonNullSites);
        for (int i = candidate.storeIndex + 1; i < code.length; i++) {
            copy.instructions.remove(code[i]);
        }
        LabelNode nonNull = new LabelNode();
        copy.instructions.add(new VarInsnNode(ALOAD, candidate.local));
        copy.instructions.add(new JumpInsnNode(IFNONNULL, nonNull));
        copy.instructions.add(nullPath);
        copy.instructions.add(nonNull);
        copy.instructions.add(nonNullPath);
        copy.localVariables = null;
        copy.maxStack = Math.max(copy.maxStack, 1);
        return new Split(copy, nullSites, nonNullSites);
    }

    private static InsnList specialize(AbstractInsnNode[] code, Candidate candidate, boolean nonNull,
                                       Map<InvokeDynamicInsnNode, InvokeDynamicInsnNode> sites) {
        Map<LabelNode, LabelNode> labels = new IdentityHashMap<>();
        for (int i = candidate.storeIndex + 1; i < code.length; i++) {
            if (code[i] instanceof LabelNode label) {
                labels.put(label, new LabelNode());
            }
        }
        InsnList result = new InsnList();
        for (int i = candidate.storeIndex + 1; i < code.length; i++) {
            AbstractInsnNode instruction = code[i];
            if (instruction instanceof VarInsnNode load && load.getOpcode() == ALOAD
                    && load.var == candidate.local && isNullBranch(load.getNext())) {
                JumpInsnNode branch = (JumpInsnNode) code[++i];
                if (nonNull == (branch.getOpcode() == IFNONNULL)) {
                    result.add(new JumpInsnNode(GOTO, labels.get(branch.label)));
                }
            } else if (!(instruction instanceof FrameNode) && !(instruction instanceof LineNumberNode)) {
                AbstractInsnNode cloned = instruction.clone(labels);
                result.add(cloned);
                if (instruction instanceof InvokeDynamicInsnNode site) {
                    sites.put(site, (InvokeDynamicInsnNode) cloned);
                }
            }
        }
        return result;
    }

    private static List<MethodNode> preserveDynamicSites(ClassNode owner, Split split) {
        if (split.nullSites.isEmpty()) {
            return List.of();
        }
        Frame<?>[] frames;
        try {
            frames = new Analyzer<>(new BasicInterpreter()).analyze(owner.name, split.method);
        } catch (AnalyzerException | RuntimeException ignored) {
            return null;
        }
        Map<AbstractInsnNode, Boolean> reachable = new IdentityHashMap<>();
        AbstractInsnNode[] instructions = split.method.instructions.toArray();
        for (int i = 0; i < instructions.length; i++) {
            reachable.put(instructions[i], frames[i] != null);
        }
        List<MethodNode> helpers = new ArrayList<>();
        int suffix = owner.methods.size();
        for (Map.Entry<InvokeDynamicInsnNode, InvokeDynamicInsnNode> entry : split.nullSites.entrySet()) {
            InvokeDynamicInsnNode first = entry.getValue();
            InvokeDynamicInsnNode second = split.nonNullSites.get(entry.getKey());
            if (!Boolean.TRUE.equals(reachable.get(first)) || !Boolean.TRUE.equals(reachable.get(second))) {
                continue;
            }
            if ((owner.access & ACC_INTERFACE) != 0
                    || !first.bsm.getOwner().equals("java/lang/invoke/LambdaMetafactory")
                    || !(first.bsm.getName().equals("metafactory") || first.bsm.getName().equals("altMetafactory"))) {
                return null;
            }
            String name;
            do {
                name = "$dezkm$lambda$" + suffix++;
            } while (hasMethodNamed(owner, name));
            helpers.add(lambdaWrapper(name, first));
            for (InvokeDynamicInsnNode site : List.of(first, second)) {
                split.method.instructions.set(site, new MethodInsnNode(INVOKESTATIC, owner.name, name, site.desc, false));
            }
        }
        return helpers;
    }

    private static boolean hasMethodNamed(ClassNode owner, String name) {
        return owner.methods.stream().anyMatch(method -> method.name.equals(name));
    }

    private static MethodNode lambdaWrapper(String name, InvokeDynamicInsnNode site) {
        MethodNode wrapper = new MethodNode(ACC_PRIVATE | ACC_STATIC | ACC_SYNTHETIC,
                name, site.desc, null, null);
        int slot = 0;
        for (Type argument : Type.getArgumentTypes(site.desc)) {
            wrapper.instructions.add(new VarInsnNode(argument.getOpcode(ILOAD), slot));
            slot += argument.getSize();
        }
        wrapper.instructions.add(site.clone(Map.of()));
        Type result = Type.getReturnType(site.desc);
        wrapper.instructions.add(new InsnNode(result.getOpcode(IRETURN)));
        wrapper.maxLocals = slot;
        wrapper.maxStack = Math.max(slot, result.getSize());
        return wrapper;
    }

    private static boolean hasLocalTypeAnnotations(MethodNode method) {
        return method.visibleLocalVariableAnnotations != null && !method.visibleLocalVariableAnnotations.isEmpty()
                || method.invisibleLocalVariableAnnotations != null && !method.invisibleLocalVariableAnnotations.isEmpty();
    }

    private static boolean isNullBranch(AbstractInsnNode instruction) {
        return instruction instanceof JumpInsnNode branch
                && (branch.getOpcode() == IFNULL || branch.getOpcode() == IFNONNULL);
    }

    private record Candidate(int storeIndex, int local, int tests) {
    }

    private record Split(MethodNode method, Map<InvokeDynamicInsnNode, InvokeDynamicInsnNode> nullSites,
                         Map<InvokeDynamicInsnNode, InvokeDynamicInsnNode> nonNullSites) {
    }
}
