package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ValueResolver;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.IincInsnNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.LookupSwitchInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.MultiANewArrayInsnNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;
import org.objectweb.asm.tree.TryCatchBlockNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;
import org.objectweb.asm.tree.analysis.Analyzer;
import org.objectweb.asm.tree.analysis.AnalyzerException;
import org.objectweb.asm.tree.analysis.Frame;
import org.objectweb.asm.tree.analysis.SourceInterpreter;
import org.objectweb.asm.tree.analysis.SourceValue;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import org.objectweb.asm.Type;

/**
 * Folds ZKM guard branches only when the guard local has one provable value
 * throughout the method. ZKM deliberately leaves another operand below many
 * guard checks, so preserving the pre-existing stack while removing the guard
 * pair is important.
 */
public final class ZkmFlowTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-flow";
    }

    @Override
    public int transform(TransformContext context) {
        if (!context.options().cleanFlow) {
            return 0;
        }

        int changes = 0;
        int touchedMethods = 0;
        int rolledBackMethods = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method) || method.instructions.size() == 0) {
                    continue;
                }
                MethodNode backup = copyMethod(method);
                StableLocals stable = collectStableLocals(context, method);
                int methodChanges = inlineStableInts(method, stable.ints)
                        + foldReferenceGuards(method, stable.references)
                        + foldLongZeroGuards(method, stable.longs);
                ValueResolver.invalidateAnalysis(method);
                methodChanges += foldResolvedBranches(context, method);
                methodChanges += foldBranchesFromFrames(context, jarClass.node().name, method);
                methodChanges += threadJumps(method);
                if (methodChanges > 0) {
                    java.util.List<BytecodeValidator.Issue> issues =
                            BytecodeValidator.validateMethod(jarClass.node(), method);
                    if (!issues.isEmpty()) {
                        int index = jarClass.node().methods.indexOf(method);
                        jarClass.node().methods.set(index, backup);
                        ValueResolver.invalidateAnalysis(method);
                        if (context.options().debug) {
                            context.log().debug("zkm-flow rolled back "
                                    + issues.get(0).location() + ": "
                                    + issues.get(0).message());
                        }
                        rolledBackMethods++;
                        continue;
                    }
                    touchedMethods++;
                    changes += methodChanges;
                }
            }
        }
        if (context.options().verbose && (changes > 0 || rolledBackMethods > 0)) {
            context.note("ZKM flow: folded " + changes + " proven guard branches across "
                    + touchedMethods + " methods; validation rolled back "
                    + rolledBackMethods + " methods.");
        }
        return changes;
    }

    private static int threadJumps(MethodNode method) {
        int changes = 0;
        for (AbstractInsnNode instruction : method.instructions) {
            if (instruction instanceof JumpInsnNode jump && jump.getOpcode() != JSR) {
                LabelNode target = finalJumpTarget(jump.label);
                if (target != jump.label) {
                    jump.label = target;
                    changes++;
                }
            } else if (instruction instanceof TableSwitchInsnNode table) {
                changes += threadSwitch(table.labels, table.dflt, target -> table.dflt = target);
            } else if (instruction instanceof LookupSwitchInsnNode lookup) {
                changes += threadSwitch(lookup.labels, lookup.dflt, target -> lookup.dflt = target);
            }
        }
        return changes;
    }

    private static int threadSwitch(java.util.List<LabelNode> labels, LabelNode fallback,
                                    java.util.function.Consumer<LabelNode> updateFallback) {
        int changes = 0;
        LabelNode target = finalJumpTarget(fallback);
        if (target != fallback) {
            updateFallback.accept(target);
            changes++;
        }
        for (int i = 0; i < labels.size(); i++) {
            LabelNode label = labels.get(i);
            target = finalJumpTarget(label);
            if (target != label) {
                labels.set(i, target);
                changes++;
            }
        }
        return changes;
    }

    private static LabelNode finalJumpTarget(LabelNode initial) {
        LabelNode target = initial;
        Set<LabelNode> visited = new HashSet<>();
        while (visited.add(target)) {
            if (AsmHelper.nextReal(target) instanceof JumpInsnNode jump && jump.getOpcode() == GOTO) {
                target = jump.label;
            } else {
                return target;
            }
        }
        return initial;
    }

    private static int foldBranchesFromFrames(TransformContext context, String owner, MethodNode method) {
        if (method.instructions.size() == 0) {
            return 0;
        }
        var frames = ValueResolver.analyzeStack(context, owner, method, Map.of(), context.controlFields());
        int changes = 0;
        for (AbstractInsnNode instruction : method.instructions.toArray()) {
            var frame = frames.get(instruction);
            LabelNode target;
            int operands;
            if (instruction instanceof JumpInsnNode branch) {
                Boolean taken = ValueResolver.branchTaken(branch.getOpcode(), frame);
                if (taken == null) {
                    continue;
                }
                target = taken ? branch.label : null;
                operands = ValueResolver.branchOperands(branch.getOpcode());
            } else if (instruction instanceof TableSwitchInsnNode table
                    && ValueResolver.numericStackValue(frame, 0) instanceof Integer key) {
                target = key >= table.min && key <= table.max ? table.labels.get(key - table.min) : table.dflt;
                operands = 1;
            } else if (instruction instanceof LookupSwitchInsnNode lookup
                    && ValueResolver.numericStackValue(frame, 0) instanceof Integer key) {
                int index = lookup.keys.indexOf(key);
                target = index >= 0 ? lookup.labels.get(index) : lookup.dflt;
                operands = 1;
            } else {
                continue;
            }
            InsnNode discard = new InsnNode(operands == 2 ? POP2 : POP);
            method.instructions.set(instruction, discard);
            if (target != null) {
                method.instructions.insert(discard, new JumpInsnNode(GOTO, target));
            }
            changes++;
        }
        return changes;
    }

    private static StableLocals collectStableLocals(TransformContext context, MethodNode method) {
        Map<Integer, Nullness> references = new HashMap<>();
        Map<Integer, Long> longs = new HashMap<>();
        Map<Integer, Integer> ints = new HashMap<>();
        Set<Integer> invalidReferences = new HashSet<>();
        Set<Integer> invalidLongs = new HashSet<>();
        Set<Integer> invalidInts = new HashSet<>();
        Set<Integer> seenIntStores = new HashSet<>();
        int firstLocal = firstNonParameterLocal(method);
        Map<AbstractInsnNode, Integer> indexes = new HashMap<>();
        AbstractInsnNode[] instructions = method.instructions.toArray();
        for (int i = 0; i < instructions.length; i++) {
            indexes.put(instructions[i], i);
        }
        Frame<SourceValue>[] sourceFrames = sourceFrames(method);

        for (AbstractInsnNode insn : instructions) {
            if (insn instanceof IincInsnNode iinc) {
                ints.remove(iinc.var);
                invalidInts.add(iinc.var);
                continue;
            }
            if (!(insn instanceof VarInsnNode store)) {
                continue;
            }
            if (store.getOpcode() == ASTORE) {
                if (store.var < firstLocal) {
                    invalidReferences.add(store.var);
                    continue;
                }
                Nullness value = referenceValue(context, AsmHelper.previousReal(store));
                mergeReference(references, invalidReferences, store.var, value);
            } else if (store.getOpcode() == LSTORE) {
                if (store.var < firstLocal) {
                    invalidLongs.add(store.var);
                    continue;
                }
                Optional<Long> value = AsmHelper.longValue(AsmHelper.previousReal(store));
                mergeLong(longs, invalidLongs, store.var, value.orElse(null));
            } else if (store.getOpcode() == ISTORE) {
                if (store.var < firstLocal) {
                    invalidInts.add(store.var);
                    continue;
                }
                seenIntStores.add(store.var);
                Optional<Integer> value = sourceFrames == null
                        ? AsmHelper.intValue(AsmHelper.previousReal(store))
                        : sourceIntValue(store, sourceFrames, indexes);
                mergeInt(ints, invalidInts, store.var, value.orElse(null));
            } else if (store.getOpcode() == ILOAD
                    && store.var >= firstLocal
                    && !seenIntStores.contains(store.var)) {
                ints.remove(store.var);
                invalidInts.add(store.var);
            }
        }
        invalidReferences.forEach(references::remove);
        invalidLongs.forEach(longs::remove);
        invalidInts.forEach(ints::remove);
        return new StableLocals(references, longs, ints);
    }

    private static Frame<SourceValue>[] sourceFrames(MethodNode method) {
        try {
            return new Analyzer<>(new SourceInterpreter()).analyze("zkm/FlowOwner", method);
        } catch (AnalyzerException | RuntimeException ignored) {
            return null;
        }
    }

    private static Optional<Integer> sourceIntValue(VarInsnNode store,
                                                    Frame<SourceValue>[] frames,
                                                    Map<AbstractInsnNode, Integer> indexes) {
        if (frames == null) {
            return Optional.empty();
        }
        Integer index = indexes.get(store);
        Frame<SourceValue> frame = index == null ? null : frames[index];
        if (frame == null || frame.getStackSize() < 1) {
            return Optional.empty();
        }
        Integer result = null;
        for (AbstractInsnNode producer : frame.getStack(frame.getStackSize() - 1).insns) {
            Optional<Integer> value = AsmHelper.intValue(producer);
            if (value.isEmpty()) {
                return Optional.empty();
            }
            if (result != null && !result.equals(value.get())) {
                return Optional.empty();
            }
            result = value.get();
        }
        return Optional.ofNullable(result);
    }

    private static int firstNonParameterLocal(MethodNode method) {
        int local = (method.access & ACC_STATIC) == 0 ? 1 : 0;
        for (Type argument : Type.getArgumentTypes(method.desc)) {
            local += argument.getSize();
        }
        return local;
    }

    private static void mergeReference(Map<Integer, Nullness> values,
                                       Set<Integer> invalid,
                                       int slot,
                                       Nullness value) {
        if (value == null || invalid.contains(slot)) {
            values.remove(slot);
            invalid.add(slot);
            return;
        }
        Nullness previous = values.putIfAbsent(slot, value);
        if (previous != null && previous != value) {
            values.remove(slot);
            invalid.add(slot);
        }
    }

    private static void mergeLong(Map<Integer, Long> values,
                                  Set<Integer> invalid,
                                  int slot,
                                  Long value) {
        if (value == null || invalid.contains(slot)) {
            values.remove(slot);
            invalid.add(slot);
            return;
        }
        Long previous = values.putIfAbsent(slot, value);
        if (previous != null && !previous.equals(value)) {
            values.remove(slot);
            invalid.add(slot);
        }
    }

    private static void mergeInt(Map<Integer, Integer> values,
                                 Set<Integer> invalid,
                                 int slot,
                                 Integer value) {
        if (value == null || invalid.contains(slot)) {
            values.remove(slot);
            invalid.add(slot);
            return;
        }
        Integer previous = values.putIfAbsent(slot, value);
        if (previous != null && !previous.equals(value)) {
            values.remove(slot);
            invalid.add(slot);
        }
    }

    private static Nullness referenceValue(TransformContext context, AbstractInsnNode producer) {
        if (producer == null) {
            return null;
        }
        if (producer.getOpcode() == ACONST_NULL) {
            return Nullness.NULL;
        }
        if (producer instanceof LdcInsnNode ldc && ldc.cst != null) {
            return Nullness.NON_NULL;
        }
        if (producer instanceof TypeInsnNode type
                && (type.getOpcode() == NEW || type.getOpcode() == ANEWARRAY)) {
            return Nullness.NON_NULL;
        }
        if (producer instanceof org.objectweb.asm.tree.IntInsnNode array && array.getOpcode() == NEWARRAY) {
            return Nullness.NON_NULL;
        }
        if (producer instanceof MultiANewArrayInsnNode) {
            return Nullness.NON_NULL;
        }
        if (producer instanceof MethodInsnNode call
                && call.getOpcode() == INVOKESPECIAL
                && call.name.equals("<init>")) {
            return Nullness.NON_NULL;
        }
        if (producer instanceof FieldInsnNode field && field.getOpcode() == GETSTATIC) {
            return context.knownValues().getStatic(field.owner, field.name, field.desc).isPresent()
                    ? Nullness.NON_NULL
                    : null;
        }
        return null;
    }

    private static int foldReferenceGuards(MethodNode method, Map<Integer, Nullness> stable) {
        int changes = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof VarInsnNode load) || load.getOpcode() != ALOAD) {
                continue;
            }
            Nullness value = stable.get(load.var);
            AbstractInsnNode next = AsmHelper.nextReal(load);
            if (value == null || !(next instanceof JumpInsnNode jump)
                    || (jump.getOpcode() != IFNULL && jump.getOpcode() != IFNONNULL)) {
                continue;
            }
            boolean take = jump.getOpcode() == IFNULL
                    ? value == Nullness.NULL
                    : value == Nullness.NON_NULL;
            replaceGuard(method, load, jump, take);
            changes++;
        }
        return changes;
    }

    private static int inlineStableInts(MethodNode method, Map<Integer, Integer> stable) {
        int changes = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof VarInsnNode load) || load.getOpcode() != ILOAD) {
                continue;
            }
            Integer value = stable.get(load.var);
            if (value == null) {
                continue;
            }
            method.instructions.set(load, AsmHelper.pushConstant(value));
            changes++;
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

    private static int foldLongZeroGuards(MethodNode method, Map<Integer, Long> stable) {
        int changes = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof VarInsnNode load) || load.getOpcode() != LLOAD) {
                continue;
            }
            Long value = stable.get(load.var);
            AbstractInsnNode zero = AsmHelper.nextReal(load);
            AbstractInsnNode compare = AsmHelper.nextReal(zero);
            AbstractInsnNode branch = AsmHelper.nextReal(compare);
            if (value == null || zero == null || zero.getOpcode() != LCONST_0
                    || compare == null || compare.getOpcode() != LCMP
                    || !(branch instanceof JumpInsnNode jump)
                    || !isIntCondition(jump.getOpcode())) {
                continue;
            }
            int comparison = Long.compare(value, 0L);
            boolean take = evaluateIntCondition(jump.getOpcode(), comparison);
            if (take) {
                method.instructions.insertBefore(load, new JumpInsnNode(GOTO, jump.label));
            }
            AsmHelper.removeInclusive(method.instructions, load, jump);
            changes++;
        }
        return changes;
    }

    private static void replaceGuard(MethodNode method,
                                     VarInsnNode load,
                                     JumpInsnNode jump,
                                     boolean take) {
        if (take) {
            method.instructions.insertBefore(load, new JumpInsnNode(GOTO, jump.label));
        }
        AsmHelper.removeInclusive(method.instructions, load, jump);
    }

    private static int foldResolvedBranches(TransformContext context, MethodNode method) {
        int changes = 0;
        for (int pass = 0; pass < 64; pass++) {
            Set<LabelNode> protectedLabels = protectedLabels(method);
            ResolvedBranch resolved = null;
            for (AbstractInsnNode insn : method.instructions.toArray()) {
                if (insn instanceof JumpInsnNode jump) {
                    resolved = resolveJump(context, method, jump);
                } else if (insn instanceof TableSwitchInsnNode table) {
                    resolved = resolveTableSwitch(context, method, table);
                } else if (insn instanceof LookupSwitchInsnNode lookup) {
                    resolved = resolveLookupSwitch(context, method, lookup);
                }
                if (resolved != null
                        && isPureExpressionRange(
                        resolved.first, resolved.terminal, protectedLabels)) {
                    break;
                }
                resolved = null;
            }
            if (resolved == null) {
                return changes;
            }

            if (resolved.target != null) {
                method.instructions.insertBefore(
                        resolved.first, new JumpInsnNode(GOTO, resolved.target));
            }
            AsmHelper.removeInclusive(
                    method.instructions, resolved.first, resolved.terminal);
            ValueResolver.invalidateAnalysis(method);
            changes++;
        }
        return changes;
    }

    private static ResolvedBranch resolveJump(TransformContext context,
                                              MethodNode method,
                                              JumpInsnNode jump) {
        int opcode = jump.getOpcode();
        AbstractInsnNode previous = AsmHelper.previousReal(jump);
        if (opcode >= IFEQ && opcode <= IFLE) {
            if (previous != null && isComparison(previous.getOpcode())) {
                return resolveComparisonJump(context, method, jump, previous);
            }
            ValueResolver.Producer value = knownProducer(
                    context, method, previous, Type.INT_TYPE);
            if (value == null) {
                return null;
            }
            int integer = ((Number) value.value()).intValue();
            LabelNode target = evaluateIntCondition(opcode, integer)
                    ? jump.label : null;
            return new ResolvedBranch(value.firstInsn(), jump, target);
        }
        if (opcode >= IF_ICMPEQ && opcode <= IF_ICMPLE) {
            ValueResolver.Producer right = knownProducer(
                    context, method, previous, Type.INT_TYPE);
            ValueResolver.Producer left = right == null ? null : knownProducer(
                    context, method,
                    AsmHelper.previousReal(right.firstInsn()), Type.INT_TYPE);
            if (left == null || right == null) {
                return null;
            }
            boolean take = evaluateIntComparison(
                    opcode,
                    ((Number) left.value()).intValue(),
                    ((Number) right.value()).intValue());
            LabelNode target = take ? jump.label : null;
            return new ResolvedBranch(left.firstInsn(), jump, target);
        }
        if ((opcode == IFNULL || opcode == IFNONNULL)
                && previous != null && previous.getOpcode() == ACONST_NULL) {
            boolean take = opcode == IFNULL;
            LabelNode target = take ? jump.label : null;
            return new ResolvedBranch(previous, jump, target);
        }
        return null;
    }

    private static ResolvedBranch resolveComparisonJump(
            TransformContext context,
            MethodNode method,
            JumpInsnNode jump,
            AbstractInsnNode comparison) {
        Type type = switch (comparison.getOpcode()) {
            case LCMP -> Type.LONG_TYPE;
            case FCMPL, FCMPG -> Type.FLOAT_TYPE;
            case DCMPL, DCMPG -> Type.DOUBLE_TYPE;
            default -> null;
        };
        if (type == null) {
            return null;
        }
        ValueResolver.Producer right = knownProducer(
                context, method, AsmHelper.previousReal(comparison), type);
        ValueResolver.Producer left = right == null ? null : knownProducer(
                context, method,
                AsmHelper.previousReal(right.firstInsn()), type);
        if (left == null || right == null) {
            return null;
        }
        int result = compare(comparison.getOpcode(), left.value(), right.value());
        LabelNode target = evaluateIntCondition(jump.getOpcode(), result)
                ? jump.label : null;
        return new ResolvedBranch(left.firstInsn(), jump, target);
    }

    private static ResolvedBranch resolveTableSwitch(
            TransformContext context,
            MethodNode method,
            TableSwitchInsnNode table) {
        ValueResolver.Producer key = knownProducer(
                context, method, AsmHelper.previousReal(table), Type.INT_TYPE);
        if (key == null) {
            return null;
        }
        int value = ((Number) key.value()).intValue();
        LabelNode target = value >= table.min && value <= table.max
                ? table.labels.get(value - table.min)
                : table.dflt;
        return new ResolvedBranch(key.firstInsn(), table, target);
    }

    private static ResolvedBranch resolveLookupSwitch(
            TransformContext context,
            MethodNode method,
            LookupSwitchInsnNode lookup) {
        ValueResolver.Producer key = knownProducer(
                context, method, AsmHelper.previousReal(lookup), Type.INT_TYPE);
        if (key == null) {
            return null;
        }
        int value = ((Number) key.value()).intValue();
        LabelNode target = lookup.dflt;
        for (int index = 0; index < lookup.keys.size(); index++) {
            if (lookup.keys.get(index) == value) {
                target = lookup.labels.get(index);
                break;
            }
        }
        return new ResolvedBranch(key.firstInsn(), lookup, target);
    }

    private static ValueResolver.Producer knownProducer(
            TransformContext context,
            MethodNode method,
            AbstractInsnNode last,
            Type type) {
        ValueResolver.Producer producer = ValueResolver.readProducer(
                context, method, last, type, 0);
        return producer != null && producer.known()
                && producer.value() instanceof Number
                ? producer : null;
    }

    private static Set<LabelNode> protectedLabels(MethodNode method) {
        Set<LabelNode> labels = new HashSet<>();
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof JumpInsnNode jump) {
                labels.add(jump.label);
            } else if (insn instanceof TableSwitchInsnNode table) {
                labels.add(table.dflt);
                labels.addAll(table.labels);
            } else if (insn instanceof LookupSwitchInsnNode lookup) {
                labels.add(lookup.dflt);
                labels.addAll(lookup.labels);
            }
        }
        for (TryCatchBlockNode block : method.tryCatchBlocks) {
            labels.add(block.start);
            labels.add(block.end);
            labels.add(block.handler);
        }
        return labels;
    }

    private static boolean isPureExpressionRange(AbstractInsnNode first,
                                                 AbstractInsnNode terminal,
                                                 Set<LabelNode> protectedLabels) {
        for (AbstractInsnNode cursor = first; cursor != null; cursor = cursor.getNext()) {
            if (cursor instanceof LabelNode label && protectedLabels.contains(label)) {
                return false;
            }
            if (cursor.getOpcode() >= 0
                    && cursor != terminal
                    && !isPureExpressionOpcode(cursor)) {
                return false;
            }
            if (cursor == terminal) {
                return true;
            }
        }
        return false;
    }

    private static boolean isPureExpressionOpcode(AbstractInsnNode insn) {
        int opcode = insn.getOpcode();
        if (opcode >= ICONST_M1 && opcode <= DCONST_1
                || opcode == BIPUSH
                || opcode == SIPUSH
                || opcode == LDC
                || opcode >= ILOAD && opcode <= DLOAD
                || opcode >= IADD && opcode <= DREM
                || opcode >= INEG && opcode <= DNEG
                || opcode >= ISHL && opcode <= LXOR
                || opcode >= I2L && opcode <= I2S
                || opcode >= LCMP && opcode <= DCMPG) {
            return true;
        }
        return opcode == ACONST_NULL;
    }

    private static boolean isComparison(int opcode) {
        return opcode >= LCMP && opcode <= DCMPG;
    }

    private static int compare(int opcode, Object left, Object right) {
        return switch (opcode) {
            case LCMP -> Long.compare(
                    ((Number) left).longValue(), ((Number) right).longValue());
            case FCMPL -> compareFloat(
                    ((Number) left).floatValue(), ((Number) right).floatValue(), -1);
            case FCMPG -> compareFloat(
                    ((Number) left).floatValue(), ((Number) right).floatValue(), 1);
            case DCMPL -> compareDouble(
                    ((Number) left).doubleValue(), ((Number) right).doubleValue(), -1);
            case DCMPG -> compareDouble(
                    ((Number) left).doubleValue(), ((Number) right).doubleValue(), 1);
            default -> throw new IllegalArgumentException(
                    "Not a comparison opcode: " + opcode);
        };
    }

    private static int compareFloat(float left, float right, int nanResult) {
        if (Float.isNaN(left) || Float.isNaN(right)) {
            return nanResult;
        }
        return left > right ? 1 : left == right ? 0 : -1;
    }

    private static int compareDouble(double left, double right, int nanResult) {
        if (Double.isNaN(left) || Double.isNaN(right)) {
            return nanResult;
        }
        return left > right ? 1 : left == right ? 0 : -1;
    }

    private static boolean isIntCondition(int opcode) {
        return opcode >= IFEQ && opcode <= IFLE;
    }

    private static boolean evaluateIntCondition(int opcode, int value) {
        return switch (opcode) {
            case IFEQ -> value == 0;
            case IFNE -> value != 0;
            case IFLT -> value < 0;
            case IFGE -> value >= 0;
            case IFGT -> value > 0;
            case IFLE -> value <= 0;
            default -> false;
        };
    }

    private static boolean evaluateIntComparison(int opcode, int left, int right) {
        return switch (opcode) {
            case IF_ICMPEQ -> left == right;
            case IF_ICMPNE -> left != right;
            case IF_ICMPLT -> left < right;
            case IF_ICMPGE -> left >= right;
            case IF_ICMPGT -> left > right;
            case IF_ICMPLE -> left <= right;
            default -> false;
        };
    }

    private enum Nullness {
        NULL,
        NON_NULL
    }

    private record StableLocals(Map<Integer, Nullness> references,
                                Map<Integer, Long> longs,
                                Map<Integer, Integer> ints) {
    }

    private record ResolvedBranch(AbstractInsnNode first,
                                  AbstractInsnNode terminal,
                                  LabelNode target) {
    }
}
