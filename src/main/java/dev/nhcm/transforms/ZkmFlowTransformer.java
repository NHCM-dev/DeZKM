package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.MultiANewArrayInsnNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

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
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method) || method.instructions.size() == 0) {
                    continue;
                }
                StableLocals stable = collectStableLocals(context, method);
                int methodChanges = foldReferenceGuards(method, stable.references)
                        + foldLongZeroGuards(method, stable.longs);
                if (methodChanges > 0) {
                    touchedMethods++;
                    changes += methodChanges;
                }
            }
        }
        if (context.options().verbose && changes > 0) {
            context.note("ZKM flow: folded " + changes + " proven guard branches across "
                    + touchedMethods + " methods.");
        }
        return changes;
    }

    private static StableLocals collectStableLocals(TransformContext context, MethodNode method) {
        Map<Integer, Nullness> references = new HashMap<>();
        Map<Integer, Long> longs = new HashMap<>();
        Set<Integer> invalidReferences = new HashSet<>();
        Set<Integer> invalidLongs = new HashSet<>();

        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof VarInsnNode store)) {
                continue;
            }
            if (store.getOpcode() == ASTORE) {
                Nullness value = referenceValue(context, AsmHelper.previousReal(store));
                mergeReference(references, invalidReferences, store.var, value);
            } else if (store.getOpcode() == LSTORE) {
                Optional<Long> value = AsmHelper.longValue(AsmHelper.previousReal(store));
                mergeLong(longs, invalidLongs, store.var, value.orElse(null));
            }
        }
        invalidReferences.forEach(references::remove);
        invalidLongs.forEach(longs::remove);
        return new StableLocals(references, longs);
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

    private enum Nullness {
        NULL,
        NON_NULL
    }

    private record StableLocals(Map<Integer, Nullness> references, Map<Integer, Long> longs) {
    }
}
