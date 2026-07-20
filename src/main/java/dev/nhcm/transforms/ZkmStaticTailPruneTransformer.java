package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.List;
import java.util.Optional;

public final class ZkmStaticTailPruneTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-static-tail-prune";
    }

    @Override
    public int transform(TransformContext context) {
        int changes = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            MethodNode clinit = findClinit(jarClass);
            if (clinit == null || context.isMethodExcluded(jarClass.node(), clinit)) {
                continue;
            }
            if (removeEntireDeadInitializer(jarClass.node(), clinit)) {
                changes++;
                continue;
            }
            AbstractInsnNode tailStart = findTailStart(jarClass.node().name, clinit);
            if (tailStart == null || tailStart == clinit.instructions.getFirst() || !safeDeadPrefix(jarClass.node(), clinit, tailStart)) {
                AbstractInsnNode suffixStart = findDeadSuffixStart(jarClass.node(), clinit);
                if (suffixStart == null) {
                    continue;
                }
                removeFromToReturn(clinit, suffixStart);
                clearDebugState(clinit);
                changes++;
                continue;
            }
            removeBefore(clinit.instructions, tailStart);
            AbstractInsnNode suffixStart = findDeadSuffixStart(jarClass.node(), clinit);
            if (suffixStart != null) {
                removeFromToReturn(clinit, suffixStart);
            }
            clearDebugState(clinit);
            changes++;
        }
        return changes;
    }

    private static boolean removeEntireDeadInitializer(ClassNode owner, MethodNode clinit) {
        AbstractInsnNode end = firstReturn(clinit);
        if (end == null || !safeDeadSegment(owner, clinit.instructions.getFirst(), end)) {
            return false;
        }
        owner.methods.remove(clinit);
        return true;
    }

    private static AbstractInsnNode findTailStart(String owner, MethodNode clinit) {
        for (AbstractInsnNode insn : clinit.instructions.toArray()) {
            if (!(insn instanceof FieldInsnNode put) || put.getOpcode() != PUTSTATIC || !put.owner.equals(owner)) {
                continue;
            }
            AbstractInsnNode start = producerStartForPut(put);
            if (start != null && suffixLooksUseful(start, owner)) {
                return start;
            }
        }
        return null;
    }

    private static AbstractInsnNode producerStartForPut(FieldInsnNode put) {
        AbstractInsnNode prev = AsmHelper.previousReal(put);
        if (prev instanceof MethodInsnNode call
                && call.getOpcode() == INVOKESTATIC
                && call.owner.equals("java/util/regex/Pattern")
                && call.name.equals("compile")
                && call.desc.equals("(Ljava/lang/String;)Ljava/util/regex/Pattern;")) {
            AbstractInsnNode arg = AsmHelper.previousReal(prev);
            return arg instanceof LdcInsnNode ldc && ldc.cst instanceof String ? arg : null;
        }
        if (prev instanceof MethodInsnNode call
                && call.getOpcode() == INVOKESTATIC
                && org.objectweb.asm.Type.getArgumentTypes(call.desc).length == 0
                && org.objectweb.asm.Type.getReturnType(call.desc).getDescriptor().equals(put.desc)) {
            return prev;
        }
        if (prev instanceof MethodInsnNode init
                && init.getOpcode() == INVOKESPECIAL
                && init.name.equals("<init>")) {
            AbstractInsnNode dup = AsmHelper.previousReal(init);
            AbstractInsnNode create = AsmHelper.previousReal(dup);
            if (dup != null
                    && dup.getOpcode() == DUP
                    && create instanceof TypeInsnNode type
                    && type.getOpcode() == NEW
                    && type.desc.equals(init.owner)) {
                return create;
            }
            AbstractInsnNode cursor = prev;
            int scanned = 0;
            while (cursor != null && scanned++ < 24) {
                if (cursor instanceof TypeInsnNode type
                        && type.getOpcode() == NEW
                        && type.desc.equals(init.owner)) {
                    return cursor;
                }
                cursor = AsmHelper.previousReal(cursor);
            }
        }
        Optional<Object> constant = AsmHelper.constantValue(prev);
        return constant.isPresent() ? prev : null;
    }

    private static boolean suffixLooksUseful(AbstractInsnNode start, String owner) {
        boolean sawOwnerPut = false;
        for (AbstractInsnNode cursor = start; cursor != null; cursor = cursor.getNext()) {
            if (cursor instanceof FieldInsnNode field && field.getOpcode() == PUTSTATIC && field.owner.equals(owner)) {
                sawOwnerPut = true;
            }
        }
        return sawOwnerPut;
    }

    private static boolean safeDeadPrefix(ClassNode owner, MethodNode clinit, AbstractInsnNode tailStart) {
        return safeDeadSegment(owner, clinit.instructions.getFirst(), tailStart);
    }

    private static AbstractInsnNode findDeadSuffixStart(ClassNode owner, MethodNode clinit) {
        AbstractInsnNode end = firstReturn(clinit);
        if (end == null) {
            return null;
        }
        AbstractInsnNode candidate = null;
        for (AbstractInsnNode cursor = clinit.instructions.getFirst(); cursor != null && cursor != end; cursor = cursor.getNext()) {
            if (isSideEffectBoundary(owner, cursor)) {
                candidate = AsmHelper.nextReal(cursor);
            }
        }
        if (candidate == null || candidate == end || !safeDeadSegment(owner, candidate, end)) {
            return null;
        }
        return candidate;
    }

    private static boolean safeDeadSegment(ClassNode owner, AbstractInsnNode start, AbstractInsnNode endExclusive) {
        boolean sawZkmPoolWork = false;
        for (AbstractInsnNode cursor = start; cursor != null && cursor != endExclusive; cursor = cursor.getNext()) {
            int opcode = cursor.getOpcode();
            if (opcode == PUTSTATIC || opcode == PUTFIELD || opcode == INVOKEDYNAMIC || opcode == ATHROW
                    || opcode == MONITORENTER || opcode == MONITOREXIT) {
                return false;
            }
            if (cursor instanceof MethodInsnNode call && !isSafePrefixCall(call) && !isDefaultSetterCall(owner, call)) {
                return false;
            }
            if (opcode == ANEWARRAY || opcode == NEWARRAY || opcode == AASTORE || opcode == LASTORE || opcode == IASTORE) {
                sawZkmPoolWork = true;
            }
        }
        return sawZkmPoolWork;
    }

    private static boolean isSideEffectBoundary(ClassNode owner, AbstractInsnNode insn) {
        int opcode = insn.getOpcode();
        if (opcode == PUTSTATIC || opcode == PUTFIELD || opcode == ATHROW || opcode == MONITORENTER || opcode == MONITOREXIT) {
            return true;
        }
        return insn instanceof MethodInsnNode call && !isSafePrefixCall(call) && !isDefaultSetterCall(owner, call);
    }

    private static boolean isSafePrefixCall(MethodInsnNode call) {
        if (call.owner.equals("java/lang/String")) {
            return true;
        }
        if (call.owner.equals("java/lang/Object") && call.name.equals("<init>")) {
            return true;
        }
        if (call.owner.startsWith("java/lang/") && call.name.endsWith("Value")) {
            return true;
        }
        return call.owner.equals("java/nio/charset/Charset")
                || call.owner.startsWith("java/nio/charset/")
                || call.owner.equals("java/util/Arrays");
    }

    private static boolean isDefaultSetterCall(ClassNode owner, MethodInsnNode call) {
        if (call.getOpcode() != INVOKESTATIC
                || !call.owner.equals(owner.name)
                || !org.objectweb.asm.Type.getReturnType(call.desc).equals(org.objectweb.asm.Type.VOID_TYPE)) {
            return false;
        }
        org.objectweb.asm.Type[] args = org.objectweb.asm.Type.getArgumentTypes(call.desc);
        if (args.length != 1 || !isArtifactField(args[0].getDescriptor())) {
            return false;
        }
        if (!isSimpleStaticSetter(owner, call, args[0])) {
            return false;
        }
        return hasDefaultArgumentBefore(call, args[0].getDescriptor());
    }

    private static boolean isSimpleStaticSetter(ClassNode owner, MethodInsnNode call, org.objectweb.asm.Type arg) {
        for (MethodNode method : owner.methods) {
            if (!method.name.equals(call.name) || !method.desc.equals(call.desc)) {
                continue;
            }
            List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
            return insns.size() == 3
                    && insns.get(0) instanceof VarInsnNode load
                    && load.var == 0
                    && load.getOpcode() == loadOpcode(arg)
                    && insns.get(1) instanceof FieldInsnNode field
                    && field.getOpcode() == PUTSTATIC
                    && field.owner.equals(owner.name)
                    && field.desc.equals(arg.getDescriptor())
                    && insns.get(2).getOpcode() == RETURN;
        }
        return false;
    }

    private static int loadOpcode(org.objectweb.asm.Type type) {
        return switch (type.getSort()) {
            case org.objectweb.asm.Type.LONG -> LLOAD;
            case org.objectweb.asm.Type.FLOAT -> FLOAD;
            case org.objectweb.asm.Type.DOUBLE -> DLOAD;
            case org.objectweb.asm.Type.ARRAY, org.objectweb.asm.Type.OBJECT -> ALOAD;
            default -> ILOAD;
        };
    }

    private static boolean hasDefaultArgumentBefore(MethodInsnNode call, String desc) {
        AbstractInsnNode cursor = AsmHelper.previousReal(call);
        int scanned = 0;
        while (cursor != null && scanned++ < 48) {
            if (isDirectDefaultValue(cursor, desc)) {
                return true;
            }
            int opcode = cursor.getOpcode();
            if (opcode == ALOAD || opcode == ILOAD || opcode == LLOAD || opcode == FLOAD || opcode == DLOAD
                    || opcode == GETSTATIC || opcode == GETFIELD || opcode == ANEWARRAY || opcode == NEWARRAY) {
                return false;
            }
            if (cursor instanceof MethodInsnNode nested && !isSafePrefixCall(nested)) {
                return false;
            }
            cursor = AsmHelper.previousReal(cursor);
        }
        return false;
    }

    private static boolean isDirectDefaultValue(AbstractInsnNode insn, String desc) {
        if (desc.startsWith("[") || desc.startsWith("L")) {
            return insn.getOpcode() == ACONST_NULL;
        }
        return switch (desc) {
            case "J" -> insn.getOpcode() == LCONST_0;
            case "F" -> insn.getOpcode() == FCONST_0;
            case "D" -> insn.getOpcode() == DCONST_0;
            default -> AsmHelper.intValue(insn).orElse(Integer.MIN_VALUE) == 0;
        };
    }

    private static boolean isArtifactField(String desc) {
        return desc.startsWith("[")
                || desc.equals("Ljava/lang/String;")
                || desc.equals("I")
                || desc.equals("Z")
                || desc.equals("B")
                || desc.equals("C")
                || desc.equals("S")
                || desc.equals("J")
                || desc.equals("F")
                || desc.equals("D");
    }

    private static void removeBefore(InsnList instructions, AbstractInsnNode tailStart) {
        AbstractInsnNode cursor = instructions.getFirst();
        while (cursor != null && cursor != tailStart) {
            AbstractInsnNode next = cursor.getNext();
            instructions.remove(cursor);
            cursor = next;
        }
    }

    private static void removeFromToReturn(MethodNode clinit, AbstractInsnNode start) {
        AbstractInsnNode end = firstReturn(clinit);
        if (end == null) {
            return;
        }
        AbstractInsnNode cursor = start;
        while (cursor != null && cursor != end) {
            AbstractInsnNode next = cursor.getNext();
            clinit.instructions.remove(cursor);
            cursor = next;
        }
    }

    private static AbstractInsnNode firstReturn(MethodNode method) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn.getOpcode() == RETURN) {
                return insn;
            }
        }
        return null;
    }

    private static void clearDebugState(MethodNode clinit) {
        if (clinit.tryCatchBlocks != null) {
            clinit.tryCatchBlocks.clear();
        }
        if (clinit.localVariables != null) {
            clinit.localVariables.clear();
        }
    }

    private static MethodNode findClinit(JarClass jarClass) {
        for (MethodNode method : jarClass.node().methods) {
            if (method.name.equals("<clinit>") && method.desc.equals("()V")) {
                return method;
            }
        }
        return null;
    }
}
