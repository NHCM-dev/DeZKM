package dev.nhcm.analysis;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ValueResolver;
import org.objectweb.asm.ConstantDynamic;
import org.objectweb.asm.Handle;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;
import org.objectweb.asm.tree.analysis.BasicValue;
import org.objectweb.asm.tree.analysis.Frame;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

/** Finds stable split MPC arguments at the callsites available in the input archive. */
public final class PackedKeyAnalysis implements Opcodes {
    private PackedKeyAnalysis() {
    }

    public static Map<MethodNode, Map<Integer, Number>> analyze(TransformContext context) {
        Map<String, List<Candidate>> candidates = findCandidates(context);
        if (candidates.isEmpty()) {
            return Map.of();
        }
        Map<TypePair, Boolean> assignability = new HashMap<>();
        for (JarClass jarClass : context.classes()) {
            ClassNode owner = jarClass.node();
            for (MethodNode method : owner.methods) {
                for (AbstractInsnNode insn : method.instructions) {
                    if (insn instanceof MethodInsnNode call) {
                        for (Candidate target : candidates.getOrDefault(call.name + call.desc, List.of())) {
                            if (matches(context, assignability, target, call.owner, call.getOpcode())) {
                                target.incoming.add(new Caller(owner.name, method, call));
                            }
                        }
                    } else if (insn instanceof InvokeDynamicInsnNode indy) {
                        markIndirect(context, candidates, assignability, indy.bsm);
                        for (Object argument : indy.bsmArgs) {
                            markIndirect(context, candidates, assignability, argument);
                        }
                    } else if (insn instanceof LdcInsnNode ldc) {
                        markIndirect(context, candidates, assignability, ldc.cst);
                    }
                }
            }
        }
        Map<MethodNode, Map<Integer, Number>> inferred = new IdentityHashMap<>();
        for (int round = 0; round < 8; round++) {
            Map<MethodNode, Map<AbstractInsnNode, Frame<BasicValue>>> frames = new IdentityHashMap<>();
            Map<MethodNode, Map<Integer, Number>> next = new IdentityHashMap<>();
            for (List<Candidate> overloads : candidates.values()) {
                for (Candidate candidate : overloads) {
                    if (candidate.indirect || candidate.incoming.isEmpty() || inferred.containsKey(candidate.method)) {
                        continue;
                    }
                    Map<Integer, Number> constants = candidate.observe(context, frames, inferred);
                    if (!constants.isEmpty()) {
                        next.put(candidate.method, constants);
                    }
                }
            }
            if (next.isEmpty()) {
                break;
            }
            inferred.putAll(next);
        }
        return inferred;
    }

    private static Map<String, List<Candidate>> findCandidates(TransformContext context) {
        Map<String, List<Candidate>> candidates = new HashMap<>();
        for (JarClass jarClass : context.classes()) {
            ClassNode owner = jarClass.node();
            if (context.isClassExcluded(owner)) {
                continue;
            }
            for (MethodNode method : owner.methods) {
                if (context.isMethodExcluded(owner, method)) {
                    continue;
                }
                Map<Integer, Integer> fragments = packedParameters(context, owner, method);
                if (!fragments.isEmpty()) {
                    candidates.computeIfAbsent(method.name + method.desc, ignored -> new ArrayList<>())
                            .add(new Candidate(owner.name, method, fragments));
                }
            }
        }
        return candidates;
    }

    private static Map<Integer, Integer> packedParameters(TransformContext context, ClassNode owner,
                                                           MethodNode method) {
        Map<Integer, Integer> arguments = new HashMap<>();
        Type[] types = Type.getArgumentTypes(method.desc);
        int slot = (method.access & ACC_STATIC) != 0 ? 0 : 1;
        for (int i = 0; i < types.length; i++) {
            int sort = types[i].getSort();
            if (sort >= Type.BOOLEAN && sort <= Type.INT || sort == Type.LONG) {
                arguments.put(slot, types.length - 1 - i);
            }
            slot += types[i].getSize();
        }
        Map<Integer, Integer> fragments = new HashMap<>();
        boolean combines = false;
        int size = 0;
        for (AbstractInsnNode cursor = method.instructions.getFirst(); cursor != null; cursor = cursor.getNext()) {
            int opcode = cursor.getOpcode();
            if (opcode < 0) {
                continue;
            }
            if (++size > 48) {
                break;
            }
            switch (opcode) {
                case ILOAD, LLOAD -> {
                    int local = ((VarInsnNode) cursor).var;
                    Integer stackOffset = arguments.get(local);
                    if (stackOffset == null) {
                        return Map.of();
                    }
                    fragments.put(local, stackOffset);
                }
                case LOR -> combines = true;
                case I2L, L2I, LSHL, LSHR, LUSHR, LAND, ISHL, ISHR, IUSHR, IAND, IOR,
                        ICONST_0, ICONST_1, ICONST_2, ICONST_3, ICONST_4, ICONST_5, ICONST_M1,
                        LCONST_0, LCONST_1, BIPUSH, SIPUSH, LDC -> {
                }
                case GETSTATIC -> {
                    FieldInsnNode field = (FieldInsnNode) cursor;
                    AbstractInsnNode xor = AsmHelper.nextReal(cursor);
                    if (size == 1 && xor instanceof VarInsnNode load && load.getOpcode() == LLOAD
                            && arguments.containsKey(load.var)) {
                        fragments.put(load.var, arguments.get(load.var));
                        xor = AsmHelper.nextReal(load);
                    }
                    AbstractInsnNode store = AsmHelper.nextReal(xor);
                    boolean packed = combines && fragments.size() >= 2;
                    boolean singleLong = !combines && fragments.size() == 1 && size <= 2;
                    if ((packed || singleLong) && field.owner.equals(owner.name)
                            && field.desc.equals("J") && context.isZkmArtifactField(owner.name, field.name, field.desc)
                            && xor != null && xor.getOpcode() == LXOR && store != null && store.getOpcode() == LSTORE) {
                        return fragments;
                    }
                    return Map.of();
                }
                default -> {
                    return Map.of();
                }
            }
        }
        return Map.of();
    }

    private static void markIndirect(TransformContext context, Map<String, List<Candidate>> candidates,
                                     Map<TypePair, Boolean> assignability, Object constant) {
        if (constant instanceof Handle handle) {
            int opcode = switch (handle.getTag()) {
                case H_INVOKEINTERFACE -> INVOKEINTERFACE;
                case H_INVOKEVIRTUAL -> INVOKEVIRTUAL;
                case H_INVOKESTATIC -> INVOKESTATIC;
                case H_INVOKESPECIAL, H_NEWINVOKESPECIAL -> INVOKESPECIAL;
                default -> -1;
            };
            if (opcode >= 0) {
                for (Candidate candidate : candidates.getOrDefault(handle.getName() + handle.getDesc(), List.of())) {
                    if (matches(context, assignability, candidate, handle.getOwner(), opcode)) {
                        candidate.indirect = true;
                    }
                }
            }
        } else if (constant instanceof ConstantDynamic dynamic) {
            markIndirect(context, candidates, assignability, dynamic.getBootstrapMethod());
            for (int i = 0; i < dynamic.getBootstrapMethodArgumentCount(); i++) {
                markIndirect(context, candidates, assignability, dynamic.getBootstrapMethodArgument(i));
            }
        }
    }

    private static boolean matches(TransformContext context, Map<TypePair, Boolean> assignability,
                                   Candidate candidate, String referenceOwner, int opcode) {
        if (candidate.owner.equals(referenceOwner)) {
            return true;
        }
        if (candidate.method.name.equals("<init>")) {
            return false;
        }
        return isAssignable(context, assignability, referenceOwner, candidate.owner)
                || (opcode == INVOKEVIRTUAL || opcode == INVOKEINTERFACE)
                && isAssignable(context, assignability, candidate.owner, referenceOwner);
    }

    private static boolean isAssignable(TransformContext context, Map<TypePair, Boolean> cache,
                                        String child, String parent) {
        return cache.computeIfAbsent(new TypePair(child, parent),
                ignored -> isAssignable(context, child, parent, new HashSet<>()));
    }

    private static boolean isAssignable(TransformContext context, String child, String parent, Set<String> seen) {
        if (child.equals(parent)) {
            return true;
        }
        if (!seen.add(child)) {
            return false;
        }
        ClassNode node = context.findClass(child).orElse(null);
        if (node == null) {
            return false;
        }
        for (String iface : node.interfaces) {
            if (isAssignable(context, iface, parent, seen)) {
                return true;
            }
        }
        return node.superName != null && isAssignable(context, node.superName, parent, seen);
    }

    private record TypePair(String child, String parent) {
    }

    private record Caller(String owner, MethodNode method, MethodInsnNode call) {
    }

    private static final class Candidate {
        final String owner;
        final MethodNode method;
        final Map<Integer, Integer> fragments;
        final List<Caller> incoming = new ArrayList<>();
        boolean indirect;

        Candidate(String owner, MethodNode method, Map<Integer, Integer> fragments) {
            this.owner = owner;
            this.method = method;
            this.fragments = fragments;
        }

        Map<Integer, Number> observe(TransformContext context,
                                     Map<MethodNode, Map<AbstractInsnNode, Frame<BasicValue>>> frames,
                                     Map<MethodNode, Map<Integer, Number>> inferred) {
            Map<Integer, Number> constants = new HashMap<>();
            for (Caller caller : incoming) {
                Frame<BasicValue> frame = frames.computeIfAbsent(caller.method,
                        ignored -> ValueResolver.analyzeNumericStack(context, caller.owner, caller.method,
                                inferred.getOrDefault(caller.method, Map.of()))).get(caller.call);
                for (Map.Entry<Integer, Integer> fragment : fragments.entrySet()) {
                    Number value = ValueResolver.numericStackValue(frame, fragment.getValue());
                    if (value == null) {
                        return Map.of();
                    }
                    Number previous = constants.putIfAbsent(fragment.getKey(), value);
                    if (previous != null && !previous.equals(value)) {
                        return Map.of();
                    }
                }
            }
            return constants;
        }
    }
}
