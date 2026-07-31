package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ValueResolver;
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

import java.util.ArrayDeque;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.Iterator;
import java.util.Map;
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
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            ClassNode owner = jarClass.node();
            for (MethodNode method : owner.methods) {
                if (context.isMethodExcluded(owner, method)
                        || method.name.equals("<clinit>")
                        || method.instructions.size() == 0) {
                    continue;
                }
                MethodNode backup = copyMethod(method);
                int traps = removeZkmTrapBlocks(context, owner, method);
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

    private static int removeZkmTrapBlocks(TransformContext context, ClassNode owner, MethodNode method) {
        if (method.tryCatchBlocks == null || method.tryCatchBlocks.isEmpty()) {
            return 0;
        }
        int removed = 0;
        Iterator<TryCatchBlockNode> iterator = method.tryCatchBlocks.iterator();
        while (iterator.hasNext()) {
            TryCatchBlockNode block = iterator.next();
            if (!isRuntimeTrapType(block.type)
                    || !(handlerIsPureRethrow(block.handler)
                    || handlerCallsPassthrough(context, owner, block.handler))) {
                continue;
            }
            iterator.remove();
            removed++;
        }
        return removed;
    }

    private static boolean isRuntimeTrapType(String type) {
        return type == null || isThrowableLike(type);
    }

    private static boolean handlerIsPureRethrow(LabelNode handler) {
        AbstractInsnNode first = AsmHelper.nextReal(handler);
        if (first != null && first.getOpcode() == ATHROW) {
            return true;
        }
        if (!(first instanceof VarInsnNode store) || store.getOpcode() != ASTORE) {
            return false;
        }
        AbstractInsnNode loadInsn = AsmHelper.nextReal(first);
        AbstractInsnNode throwInsn = AsmHelper.nextReal(loadInsn);
        return loadInsn instanceof VarInsnNode load
                && load.getOpcode() == ALOAD
                && load.var == store.var
                && throwInsn != null
                && throwInsn.getOpcode() == ATHROW;
    }

    private static boolean handlerCallsPassthrough(TransformContext context, ClassNode owner, LabelNode handler) {
        AbstractInsnNode first = AsmHelper.nextReal(handler);
        if (first instanceof MethodInsnNode call
                && call.getOpcode() == INVOKESTATIC
                && AsmHelper.nextReal(first) instanceof InsnNode next
                && next.getOpcode() == ATHROW) {
            return isExceptionPassthrough(context, owner.name, call);
        }

        if (first instanceof VarInsnNode store && store.getOpcode() == ASTORE) {
            AbstractInsnNode loadInsn = AsmHelper.nextReal(first);
            AbstractInsnNode callInsn = AsmHelper.nextReal(loadInsn);
            AbstractInsnNode throwInsn = AsmHelper.nextReal(callInsn);
            return loadInsn instanceof VarInsnNode load
                    && load.getOpcode() == ALOAD
                    && load.var == store.var
                    && callInsn instanceof MethodInsnNode call
                    && call.getOpcode() == INVOKESTATIC
                    && throwInsn instanceof InsnNode athrow
                    && athrow.getOpcode() == ATHROW
                    && isExceptionPassthrough(context, owner.name, call);
        }

        return false;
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
                .filter(method -> (method.access & ACC_STATIC) != 0 && (method.access & ACC_PRIVATE) != 0)
                .filter(ZkmExceptionTrapCleanupTransformer::isSimpleIdentityReturn)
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
        if (method.tryCatchBlocks != null) {
            for (TryCatchBlockNode block : method.tryCatchBlocks) {
                add(queue, reachable, block.start);
                add(queue, reachable, block.end);
                add(queue, reachable, block.handler);
            }
        }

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

        int removed = 0;
        for (AbstractInsnNode insn : insns) {
            if (!reachable.contains(insn)) {
                instructions.remove(insn);
                removed++;
            }
        }
        scrubDeadMetadata(method, indexes, reachable);
        return removed;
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
