package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ValueResolver;
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LineNumberNode;
import org.objectweb.asm.tree.LocalVariableNode;
import org.objectweb.asm.tree.LookupSwitchInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;
import org.objectweb.asm.tree.TryCatchBlockNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.io.IOException;
import java.io.InputStream;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

public final class ZkmExceptionTrapCleanupTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-trap-cleanup";
    }

    @Override
    public int transform(TransformContext context) {
        if (!context.options().cleanFlow) {
            return 0;
        }

        int removedTryCatch = 0;
        int removedUnreachable = 0;
        int touchedMethods = 0;
        int rolledBackMethods = 0;
        ThrowableHierarchy hierarchy = new ThrowableHierarchy(context);
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            ClassNode owner = jarClass.node();
            for (MethodNode method : owner.methods) {
                if (context.isMethodExcluded(owner, method)
                        || method.instructions.size() == 0
                        || hasLegacySubroutine(method)) {
                    continue;
                }
                MethodNode backup = copyMethod(method);
                int traps = removeZkmTrapBlocks(context, owner, method, hierarchy);
                int unreachable = removeUnreachable(method);
                if (traps > 0 || unreachable > 0) {
                    java.util.List<BytecodeValidator.Issue> issues =
                            BytecodeValidator.validateMethod(owner, method);
                    if (!issues.isEmpty()) {
                        int index = owner.methods.indexOf(method);
                        owner.methods.set(index, backup);
                        ValueResolver.invalidateAnalysis(method);
                        if (context.options().debug) {
                            context.log().debug("zkm-trap-cleanup rolled back "
                                    + issues.get(0).location() + ": "
                                    + issues.get(0).message());
                        }
                        rolledBackMethods++;
                        continue;
                    }
                    touchedMethods++;
                }
                removedTryCatch += traps;
                removedUnreachable += unreachable;
            }
        }

        int changes = removedTryCatch + removedUnreachable;
        if (context.options().verbose && (changes > 0 || rolledBackMethods > 0)) {
            context.note("ZKM exception traps: removed " + removedTryCatch + " try/catch blocks and "
                    + removedUnreachable + " unreachable instructions across " + touchedMethods
                    + " methods; validation rolled back " + rolledBackMethods + " methods.");
        }
        return changes;
    }

    private static MethodNode copyMethod(MethodNode method) {
        MethodNode copy = new MethodNode(ASM9, method.access, method.name, method.desc,
                method.signature,
                method.exceptions == null ? null : method.exceptions.toArray(String[]::new));
        method.accept(copy);
        return copy;
    }

    private static boolean hasLegacySubroutine(MethodNode method) {
        for (AbstractInsnNode instruction : method.instructions) {
            if (instruction.getOpcode() == JSR || instruction.getOpcode() == RET) {
                return true;
            }
        }
        return false;
    }

    private static int removeZkmTrapBlocks(TransformContext context,
                                           ClassNode owner,
                                           MethodNode method,
                                           ThrowableHierarchy hierarchy) {
        if (method.tryCatchBlocks == null || method.tryCatchBlocks.isEmpty()) {
            return 0;
        }
        Map<AbstractInsnNode, Integer> positions = instructionIndexes(method);
        Map<TryCatchBlockNode, AbstractInsnNode> candidates = new IdentityHashMap<>();
        Set<TryCatchBlockNode> selected = new LinkedHashSet<>();
        for (TryCatchBlockNode block : method.tryCatchBlocks) {
            AbstractInsnNode rethrow = identityRethrowInstruction(context, owner, block);
            if (rethrow != null) {
                candidates.put(block, rethrow);
                selected.add(block);
            }
        }
        if (selected.isEmpty()) {
            return 0;
        }

        // Prove the whole identity-rethrow group against the ordered handlers
        // that will remain. Rejected members are restored until a fixed point.
        boolean changed;
        do {
            changed = false;
            for (TryCatchBlockNode block : new ArrayList<>(selected)) {
                AbstractInsnNode rethrow = candidates.get(block);
                if (hasExternalHandlerEntry(method, block, rethrow, selected)
                        || participatesInRethrowCycle(block, block, candidates, selected,
                        positions, hierarchy, new HashSet<>())
                        || !hasEquivalentResidualHandlers(method, block, rethrow,
                        positions, hierarchy, selected)) {
                    selected.remove(block);
                    changed = true;
                }
            }
        } while (changed && !selected.isEmpty());

        if (selected.isEmpty()) {
            return 0;
        }
        method.tryCatchBlocks.removeAll(selected);
        return selected.size();
    }

    private static boolean participatesInRethrowCycle(TryCatchBlockNode origin,
                                                       TryCatchBlockNode current,
                                                       Map<TryCatchBlockNode, AbstractInsnNode> rethrows,
                                                       Set<TryCatchBlockNode> selected,
                                                       Map<AbstractInsnNode, Integer> positions,
                                                       ThrowableHierarchy hierarchy,
                                                       Set<TryCatchBlockNode> visited) {
        if (!visited.add(current)) {
            return false;
        }
        AbstractInsnNode rethrow = rethrows.get(current);
        Integer rethrowPosition = positions.get(rethrow);
        if (rethrowPosition == null) {
            return true;
        }
        for (TryCatchBlockNode target : selected) {
            Integer start = positions.get(target.start);
            Integer end = positions.get(target.end);
            if (start == null || end == null
                    || rethrowPosition < start || rethrowPosition >= end
                    || !hierarchy.mayShareSubtype(current.type, target.type)) {
                continue;
            }
            if (target == origin) {
                return true;
            }
            if (participatesInRethrowCycle(origin, target, rethrows, selected,
                    positions, hierarchy, visited)) {
                return true;
            }
        }
        return false;
    }

    private static boolean isRuntimeTrapType(String type) {
        return type != null && isThrowableLike(type);
    }

    private static AbstractInsnNode identityRethrowInstruction(TransformContext context,
                                                               ClassNode owner,
                                                               TryCatchBlockNode block) {
        if (!isRuntimeTrapType(block.type)
                || hasTypeAnnotations(block)
                || !hasExecutableRange(block)) {
            return null;
        }
        AbstractInsnNode first = AsmHelper.nextReal(block.handler);
        if (first != null && first.getOpcode() == ATHROW) {
            return first;
        }
        if (first instanceof MethodInsnNode call
                && call.getOpcode() == INVOKESTATIC
                && AsmHelper.nextReal(first) instanceof InsnNode next
                && next.getOpcode() == ATHROW
                && isExceptionPassthrough(context, owner.name, call)) {
            return next;
        }
        if (first instanceof VarInsnNode store && store.getOpcode() == ASTORE) {
            AbstractInsnNode loadInsn = AsmHelper.nextReal(first);
            if (!(loadInsn instanceof VarInsnNode load)
                    || load.getOpcode() != ALOAD
                    || load.var != store.var) {
                return null;
            }
            AbstractInsnNode next = AsmHelper.nextReal(loadInsn);
            if (next != null && next.getOpcode() == ATHROW) {
                return next;
            }
            if (next instanceof MethodInsnNode call
                    && call.getOpcode() == INVOKESTATIC
                    && isExceptionPassthrough(context, owner.name, call)) {
                AbstractInsnNode throwInsn = AsmHelper.nextReal(next);
                if (throwInsn != null && throwInsn.getOpcode() == ATHROW) {
                    return throwInsn;
                }
            }
        }
        return null;
    }

    private static boolean hasTypeAnnotations(TryCatchBlockNode block) {
        return block.visibleTypeAnnotations != null && !block.visibleTypeAnnotations.isEmpty()
                || block.invisibleTypeAnnotations != null && !block.invisibleTypeAnnotations.isEmpty();
    }

    private static boolean hasExecutableRange(TryCatchBlockNode block) {
        for (AbstractInsnNode insn = block.start; insn != null && insn != block.end; insn = insn.getNext()) {
            if (insn.getOpcode() >= 0) {
                return true;
            }
        }
        return false;
    }

    private static Map<AbstractInsnNode, Integer> instructionIndexes(MethodNode method) {
        Map<AbstractInsnNode, Integer> positions = new IdentityHashMap<>();
        int index = 0;
        for (AbstractInsnNode insn = method.instructions.getFirst(); insn != null; insn = insn.getNext()) {
            positions.put(insn, index++);
        }
        return positions;
    }

    private static boolean hasEquivalentResidualHandlers(MethodNode method,
                                                         TryCatchBlockNode removed,
                                                         AbstractInsnNode rethrow,
                                                         Map<AbstractInsnNode, Integer> positions,
                                                         ThrowableHierarchy hierarchy,
                                                         Set<TryCatchBlockNode> removedBlocks) {
        Integer start = positions.get(removed.start);
        Integer end = positions.get(removed.end);
        Integer rethrowPosition = positions.get(rethrow);
        if (start == null || end == null || rethrowPosition == null
                || start >= end
                || start <= rethrowPosition && rethrowPosition < end) {
            return false;
        }

        List<String> rethrowHandlers = handlerSignature(method, removedBlocks,
                removed.type, rethrowPosition, positions, hierarchy);
        for (AbstractInsnNode insn = method.instructions.getFirst(); insn != null; insn = insn.getNext()) {
            Integer position = positions.get(insn);
            if (position == null || position < start || position >= end || insn.getOpcode() < 0) {
                continue;
            }
            if (!handlerSignature(method, removedBlocks, removed.type,
                    position, positions, hierarchy)
                    .equals(rethrowHandlers)) {
                return false;
            }
        }
        return true;
    }

    private static List<String> handlerSignature(MethodNode method,
                                                 Set<TryCatchBlockNode> removedBlocks,
                                                 String thrownType,
                                                 int position,
                                                 Map<AbstractInsnNode, Integer> positions,
                                                 ThrowableHierarchy hierarchy) {
        List<String> signature = new ArrayList<>();
        for (TryCatchBlockNode block : method.tryCatchBlocks) {
            if (removedBlocks.contains(block)) {
                continue;
            }
            Integer start = positions.get(block.start);
            Integer end = positions.get(block.end);
            Integer handler = positions.get(block.handler);
            if (start != null && end != null && handler != null
                    && start <= position && position < end
                    && hierarchy.mayShareSubtype(thrownType, block.type)) {
                signature.add((block.type == null ? "*" : block.type) + "@" + handler);
            }
        }
        return signature;
    }

    private static boolean hasExternalHandlerEntry(MethodNode method,
                                                   TryCatchBlockNode candidate,
                                                   AbstractInsnNode rethrow,
                                                   Set<TryCatchBlockNode> selected) {
        for (TryCatchBlockNode block : method.tryCatchBlocks) {
            if (block != candidate && block.handler == candidate.handler
                    && !selected.contains(block)) {
                return true;
            }
        }

        AbstractInsnNode first = AsmHelper.nextReal(candidate.handler);
        AbstractInsnNode previous = AsmHelper.previousReal(first);
        if (previous == null || canFallThrough(previous.getOpcode())) {
            return true;
        }

        Set<AbstractInsnNode> body = java.util.Collections.newSetFromMap(new IdentityHashMap<>());
        for (AbstractInsnNode insn = first; insn != null; insn = insn.getNext()) {
            if (insn.getOpcode() >= 0) {
                body.add(insn);
            }
            if (insn == rethrow) {
                break;
            }
        }
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof JumpInsnNode jump && targetsBody(jump.label, body)) {
                return true;
            }
            if (insn instanceof TableSwitchInsnNode table) {
                if (targetsBody(table.dflt, body)) {
                    return true;
                }
                for (LabelNode label : table.labels) {
                    if (targetsBody(label, body)) {
                        return true;
                    }
                }
            }
            if (insn instanceof LookupSwitchInsnNode lookup) {
                if (targetsBody(lookup.dflt, body)) {
                    return true;
                }
                for (LabelNode label : lookup.labels) {
                    if (targetsBody(label, body)) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    private static boolean targetsBody(LabelNode label, Set<AbstractInsnNode> body) {
        return body.contains(AsmHelper.nextReal(label));
    }

    private static boolean canFallThrough(int opcode) {
        return opcode != GOTO
                && opcode != JSR
                && opcode != RET
                && opcode != ATHROW
                && (opcode < IRETURN || opcode > RETURN)
                && opcode != TABLESWITCH
                && opcode != LOOKUPSWITCH;
    }

    private static final class ThrowableHierarchy {
        private final TransformContext context;
        private final Map<String, SuperType> cache = new HashMap<>();

        private ThrowableHierarchy(TransformContext context) {
            this.context = context;
        }

        private boolean mayShareSubtype(String first, String second) {
            if (first == null || second == null || first.equals(second)) {
                return true;
            }
            Optional<Boolean> firstFromSecond = isAssignableFrom(first, second);
            if (firstFromSecond.orElse(false)) {
                return true;
            }
            Optional<Boolean> secondFromFirst = isAssignableFrom(second, first);
            if (secondFromFirst.orElse(false)) {
                return true;
            }
            return firstFromSecond.isEmpty() || secondFromFirst.isEmpty();
        }

        private Optional<Boolean> isAssignableFrom(String parent, String child) {
            Set<String> visited = new HashSet<>();
            String current = child;
            while (current != null && visited.add(current)) {
                if (parent.equals(current)) {
                    return Optional.of(true);
                }
                SuperType resolved = cache.computeIfAbsent(current, this::resolveSuperType);
                if (!resolved.known) {
                    return Optional.empty();
                }
                current = resolved.name;
            }
            return Optional.of(false);
        }

        private SuperType resolveSuperType(String internalName) {
            Optional<ClassNode> inputClass = context.findClass(internalName);
            if (inputClass.isPresent()) {
                return new SuperType(true, inputClass.get().superName);
            }
            if (internalName.equals("java/lang/Object")) {
                return new SuperType(true, null);
            }
            try (InputStream stream = ClassLoader.getSystemResourceAsStream(internalName + ".class")) {
                if (stream == null) {
                    return new SuperType(false, null);
                }
                return new SuperType(true, new ClassReader(stream).getSuperName());
            } catch (IOException | RuntimeException ignored) {
                return new SuperType(false, null);
            }
        }
    }

    private record SuperType(boolean known, String name) {
    }

    private static boolean isExceptionPassthrough(TransformContext context, String currentOwner, MethodInsnNode call) {
        if (!call.owner.equals(currentOwner)) {
            return false;
        }
        String throwableType = sameObjectArgumentAndReturn(call.desc);
        if (throwableType == null || !isThrowableLike(throwableType)) {
            return false;
        }
        return context.findMethod(call.owner, call.name, call.desc)
                .filter(method -> (method.access & ACC_STATIC) != 0
                        && (method.access & (ACC_SYNCHRONIZED | ACC_NATIVE | ACC_ABSTRACT)) == 0
                        && !context.isMethodExcluded(call.owner, call.name, call.desc))
                .filter(ZkmExceptionTrapCleanupTransformer::isSimpleIdentityReturn)
                .map(method -> {
                    context.markGeneratedHelper(call.owner, method);
                    return method;
                })
                .isPresent();
    }

    private static String sameObjectArgumentAndReturn(String desc) {
        int endArg = desc.indexOf(';');
        int close = desc.indexOf(')');
        if (!desc.startsWith("(L") || endArg < 0 || close != endArg + 1 || close + 1 >= desc.length()) {
            return null;
        }
        String arg = desc.substring(2, endArg);
        String ret = desc.substring(close + 1);
        if (!ret.equals("L" + arg + ";")) {
            return null;
        }
        return arg;
    }

    private static boolean isThrowableLike(String internalName) {
        return internalName.equals("java/lang/Throwable")
                || internalName.equals("java/lang/Exception")
                || internalName.equals("java/lang/RuntimeException")
                || internalName.endsWith("Exception")
                || internalName.endsWith("Error");
    }

    private static boolean isSimpleIdentityReturn(MethodNode method) {
        java.util.List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        return insns.size() == 2
                && insns.get(0) instanceof VarInsnNode load
                && load.getOpcode() == ALOAD
                && load.var == 0
                && insns.get(1).getOpcode() == ARETURN;
    }

    private static int removeUnreachable(MethodNode method) {
        InsnList instructions = method.instructions;
        if (instructions.size() == 0) {
            return 0;
        }

        AbstractInsnNode[] insns = instructions.toArray();
        Map<AbstractInsnNode, Integer> indexes = new IdentityHashMap<>();
        for (int i = 0; i < insns.length; i++) {
            indexes.put(insns[i], i);
        }

        Set<AbstractInsnNode> reachable = new HashSet<>();
        ArrayDeque<AbstractInsnNode> queue = new ArrayDeque<>();
        add(queue, reachable, instructions.getFirst());
        List<TryCatchBlockNode> unentered = new ArrayList<>(method.tryCatchBlocks);
        Set<TryCatchBlockNode> active = new HashSet<>();
        while (!queue.isEmpty()) {
            followNormalEdges(queue, reachable);
            var iterator = unentered.iterator();
            while (iterator.hasNext()) {
                TryCatchBlockNode block = iterator.next();
                int start = indexes.getOrDefault(block.start, -1);
                int end = indexes.getOrDefault(block.end, -1);
                for (int i = start; i >= 0 && i < end; i++) {
                    if (insns[i].getOpcode() >= 0 && reachable.contains(insns[i])) {
                        active.add(block);
                        iterator.remove();
                        add(queue, reachable, block.handler);
                        break;
                    }
                }
            }
        }
        for (TryCatchBlockNode block : active) {
            reachable.add(block.start);
            reachable.add(block.end);
        }
        method.tryCatchBlocks.removeAll(unentered);

        int removed = unentered.size();
        for (AbstractInsnNode insn : insns) {
            if (!reachable.contains(insn)) {
                instructions.remove(insn);
                removed++;
            }
        }
        if (removed != 0) {
            scrubDeadMetadata(method, indexes, reachable);
        }
        return removed;
    }

    private static void followNormalEdges(ArrayDeque<AbstractInsnNode> queue, Set<AbstractInsnNode> reachable) {
        while (!queue.isEmpty()) {
            AbstractInsnNode insn = queue.removeFirst();
            int opcode = insn.getOpcode();
            if (opcode < 0 || insn instanceof LineNumberNode) {
                add(queue, reachable, insn.getNext());
                continue;
            }
            if (insn instanceof JumpInsnNode jump) {
                add(queue, reachable, jump.label);
                if (opcode != GOTO && opcode != JSR) {
                    add(queue, reachable, insn.getNext());
                }
                continue;
            }
            if (insn instanceof TableSwitchInsnNode table) {
                add(queue, reachable, table.dflt);
                for (LabelNode label : table.labels) {
                    add(queue, reachable, label);
                }
                continue;
            }
            if (insn instanceof LookupSwitchInsnNode lookup) {
                add(queue, reachable, lookup.dflt);
                for (LabelNode label : lookup.labels) {
                    add(queue, reachable, label);
                }
                continue;
            }
            if (isTerminal(opcode)) {
                continue;
            }
            add(queue, reachable, insn.getNext());
        }

    }

    private static void add(ArrayDeque<AbstractInsnNode> queue,
                            Set<AbstractInsnNode> reachable,
                            AbstractInsnNode insn) {
        if (insn != null && reachable.add(insn)) {
            queue.add(insn);
        }
    }

    private static boolean isTerminal(int opcode) {
        return opcode == ATHROW || opcode >= IRETURN && opcode <= RETURN;
    }

    private static void scrubDeadMetadata(MethodNode method,
                                          Map<AbstractInsnNode, Integer> originalIndexes,
                                          Set<AbstractInsnNode> reachable) {
        if (method.tryCatchBlocks != null) {
            method.tryCatchBlocks.removeIf(block -> !reachable.contains(block.start)
                    || !reachable.contains(block.end)
                    || !reachable.contains(block.handler)
                    || sameOrInvertedRange(block.start, block.end, originalIndexes));
        }
        if (method.localVariables != null) {
            method.localVariables.removeIf(local -> !localLabelAlive(local, reachable));
        }
        if (method.visibleLocalVariableAnnotations != null) {
            method.visibleLocalVariableAnnotations.clear();
        }
        if (method.invisibleLocalVariableAnnotations != null) {
            method.invisibleLocalVariableAnnotations.clear();
        }
    }

    private static boolean sameOrInvertedRange(LabelNode start,
                                               LabelNode end,
                                               Map<AbstractInsnNode, Integer> originalIndexes) {
        Integer startIndex = originalIndexes.get(start);
        Integer endIndex = originalIndexes.get(end);
        return startIndex == null || endIndex == null || startIndex >= endIndex;
    }

    private static boolean localLabelAlive(LocalVariableNode local, Set<AbstractInsnNode> reachable) {
        return reachable.contains(local.start) && reachable.contains(local.end);
    }
}
