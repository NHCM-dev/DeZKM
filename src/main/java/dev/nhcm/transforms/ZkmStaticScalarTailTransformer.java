package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ZkmAlgorithms;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TryCatchBlockNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.ArrayList;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;

/** Collapses the legacy ZKM long-scalar state machine commonly appended to a class initializer. */
public final class ZkmStaticScalarTailTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-static-scalar-tail";
    }

    @Override
    public int transform(TransformContext context) {
        int changes = 0;
        int localFlows = 0;
        int desTails = 0;
        int legacyTails = 0;
        for (JarClass jarClass : context.classes()) {
            ClassNode owner = jarClass.node();
            if (context.isClassExcluded(owner)) {
                continue;
            }
            MethodNode clinit = findClinit(owner);
            if (clinit == null || context.isMethodExcluded(owner, clinit)) {
                continue;
            }
            int collapsedLocals = collapseLocalLongFlows(context, owner, clinit);
            localFlows += collapsedLocals;
            changes += collapsedLocals;
            Tail tail = findDesTail(context, owner, clinit);
            boolean desTail = tail != null;
            if (tail == null) {
                tail = findTail(context, owner, clinit);
            }
            if (tail == null) {
                continue;
            }

            List<TryCatchBlockNode> removedTryCatch = containedTailTryCatchBlocks(clinit, tail);
            if (removedTryCatch == null) {
                continue;
            }
            MethodNode backup = copyMethod(clinit);
            InsnList replacement = new InsnList();
            replacement.add(AsmHelper.pushConstant(tail.value));
            replacement.add(new FieldInsnNode(PUTSTATIC,
                    tail.field.owner, tail.field.name, tail.field.desc));
            replacement.add(new InsnNode(RETURN));
            clinit.instructions.insertBefore(tail.start, replacement);
            AsmHelper.removeInclusive(clinit.instructions, tail.start, tail.end);
            clinit.tryCatchBlocks.removeAll(removedTryCatch);

            List<BytecodeValidator.Issue> issues = BytecodeValidator.validate(owner);
            if (!issues.isEmpty()) {
                int index = owner.methods.indexOf(clinit);
                owner.methods.set(index, backup);
                if (context.options().debug) {
                    context.log().debug("scalar-tail decode rolled back " + owner.name + ": "
                            + issues.get(0).message());
                }
                continue;
            }
            context.knownValues().putStatic(tail.field.owner, tail.field.name, tail.field.desc, tail.value);
            context.markZkmArtifactField(tail.field.owner, tail.field.name, tail.field.desc);
            if (desTail) {
                desTails++;
            } else {
                legacyTails++;
            }
            changes++;
        }
        if (context.options().verbose && changes > 0) {
            context.note("ZKM scalar tails: decoded " + desTails + " DES long fields, "
                    + legacyTails + " legacy long fields, and collapsed "
                    + localFlows + " local long state machines.");
        }
        return changes;
    }

    private static Tail findDesTail(TransformContext context,
                                    ClassNode owner,
                                    MethodNode method) {
        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        for (int start = 0; start < insns.size(); start++) {
            if (!(insns.get(start) instanceof LdcInsnNode marker)
                    || !marker.cst.equals("DES/CBC/NoPadding")) {
                continue;
            }
            int end = findReturn(insns, start, 600);
            if (end < 0) {
                continue;
            }

            int cipherInit = -1;
            int doFinal = -1;
            FieldInsnNode target = null;
            int byteLoads = 0;
            int longOrs = 0;
            boolean safe = true;
            for (int index = start; index <= end; index++) {
                AbstractInsnNode insn = insns.get(index);
                if (insn instanceof InvokeDynamicInsnNode) {
                    safe = false;
                    break;
                }
                if (insn instanceof MethodInsnNode call) {
                    if (!call.owner.startsWith("javax/crypto/")) {
                        safe = false;
                        break;
                    }
                    if (call.owner.equals("javax/crypto/Cipher")
                            && call.name.equals("init")
                            && call.desc.equals(
                            "(ILjava/security/Key;Ljava/security/spec/AlgorithmParameterSpec;)V")) {
                        cipherInit = index;
                    } else if (call.owner.equals("javax/crypto/Cipher")
                            && call.name.equals("doFinal")
                            && call.desc.equals("([B)[B")) {
                        doFinal = index;
                    }
                }
                if (insn instanceof FieldInsnNode field) {
                    if (field.getOpcode() != PUTSTATIC
                            || !field.owner.equals(owner.name)
                            || !field.desc.equals("J")
                            || context.isFieldExcluded(field.owner, field.name, field.desc)
                            || target != null) {
                        safe = false;
                        break;
                    }
                    target = field;
                }
                if (insn.getOpcode() == BALOAD) {
                    byteLoads++;
                } else if (insn.getOpcode() == LOR) {
                    longOrs++;
                } else if (insn.getOpcode() == MONITORENTER
                        || insn.getOpcode() == MONITOREXIT
                        || insn.getOpcode() == PUTFIELD) {
                    safe = false;
                    break;
                }
            }
            if (!safe || target == null || cipherInit <= start
                    || doFinal <= cipherInit || byteLoads != 8 || longOrs != 7) {
                continue;
            }

            List<Long> keyConstants = longConstants(insns, start, cipherInit);
            List<Long> encryptedConstants = longConstants(insns, cipherInit + 1, doFinal);
            if (keyConstants.size() != 1 || encryptedConstants.size() != 1) {
                continue;
            }
            try {
                byte[] decrypted = ZkmAlgorithms.decryptDesBytes(
                        ZkmAlgorithms.longToBytes(encryptedConstants.get(0)),
                        keyConstants.get(0),
                        "DES/CBC/NoPadding");
                if (decrypted.length != 8) {
                    continue;
                }
                return new Tail(insns.get(start), insns.get(end), target,
                        ZkmAlgorithms.bytesToLong(decrypted, 0));
            } catch (Exception ignored) {
            }
        }
        return null;
    }

    private static int findReturn(List<AbstractInsnNode> insns, int start, int limit) {
        int end = Math.min(insns.size(), start + limit);
        for (int index = start; index < end; index++) {
            if (insns.get(index).getOpcode() == RETURN) {
                return index;
            }
        }
        return -1;
    }

    private static List<Long> longConstants(List<AbstractInsnNode> insns,
                                            int start,
                                            int end) {
        List<Long> values = new ArrayList<>();
        for (int index = start; index < end; index++) {
            AsmHelper.longValue(insns.get(index)).ifPresent(values::add);
        }
        return values;
    }

    private static List<TryCatchBlockNode> containedTailTryCatchBlocks(
            MethodNode method,
            Tail tail) {
        Map<AbstractInsnNode, Integer> indexes = new IdentityHashMap<>();
        AbstractInsnNode[] instructions = method.instructions.toArray();
        for (int index = 0; index < instructions.length; index++) {
            indexes.put(instructions[index], index);
        }
        int start = indexes.getOrDefault(tail.start, -1);
        int end = indexes.getOrDefault(tail.end, -1);
        if (start < 0 || end < start) {
            return null;
        }
        List<TryCatchBlockNode> contained = new ArrayList<>();
        for (TryCatchBlockNode block : method.tryCatchBlocks) {
            int blockStart = indexes.getOrDefault(block.start, -1);
            int blockEnd = indexes.getOrDefault(block.end, -1);
            int handler = indexes.getOrDefault(block.handler, -1);
            if (blockStart < 0 || blockEnd < 0 || handler < 0) {
                return null;
            }
            boolean touches = blockStart <= end && blockEnd >= start
                    || handler >= start && handler <= end;
            if (!touches) {
                continue;
            }
            if (blockStart < start || blockEnd > end || handler < start || handler > end) {
                return null;
            }
            contained.add(block);
        }
        return contained;
    }

    private static int collapseLocalLongFlows(TransformContext context,
                                              ClassNode owner,
                                              MethodNode method) {
        int changes = 0;
        while (true) {
            LocalLongFlow flow = findLocalLongFlow(method);
            if (flow == null) {
                return changes;
            }
            MethodNode backup = copyMethod(method);
            InsnList replacement = new InsnList();
            replacement.add(AsmHelper.pushConstant(flow.value));
            replacement.add(new VarInsnNode(LSTORE, flow.local));
            method.instructions.insertBefore(flow.start, replacement);
            AbstractInsnNode end = flow.tail.getPrevious();
            AsmHelper.removeInclusive(method.instructions, flow.start, end);

            List<BytecodeValidator.Issue> issues = BytecodeValidator.validate(owner);
            if (!issues.isEmpty()) {
                int index = owner.methods.indexOf(method);
                owner.methods.set(index, backup);
                if (context.options().debug) {
                    context.log().debug("local scalar-flow decode rolled back " + owner.name + ": "
                            + issues.get(0).message());
                }
                return changes;
            }
            changes++;
        }
    }

    private static LocalLongFlow findLocalLongFlow(MethodNode method) {
        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        for (int i = 0; i + 13 < insns.size(); i++) {
            Optional<Long> encrypted = AsmHelper.longValue(insns.get(i));
            if (encrypted.isEmpty()
                    || AsmHelper.intValue(insns.get(i + 1)).orElse(0) != -1
                    || !(insns.get(i + 2) instanceof JumpInsnNode toHandler)
                    || toHandler.getOpcode() != GOTO
                    || !(insns.get(i + 3) instanceof VarInsnNode store)
                    || store.getOpcode() != LSTORE
                    || !(insns.get(i + 4) instanceof JumpInsnNode toTail)
                    || toTail.getOpcode() != GOTO
                    || insns.get(i + 5).getOpcode() != DUP_X2
                    || insns.get(i + 6).getOpcode() != POP) {
                continue;
            }
            Optional<Long> key = AsmHelper.longValue(insns.get(i + 7));
            if (key.isEmpty()
                    || insns.get(i + 8).getOpcode() != LXOR
                    || insns.get(i + 9).getOpcode() != DUP2_X1
                    || insns.get(i + 10).getOpcode() != POP2
                    || insns.get(i + 11).getOpcode() != POP
                    || !(insns.get(i + 12) instanceof JumpInsnNode toStore)
                    || toStore.getOpcode() != GOTO) {
                continue;
            }
            AbstractInsnNode tail = insns.get(i + 13);
            if (AsmHelper.nextReal(toHandler.label) != insns.get(i + 5)
                    || AsmHelper.nextReal(toStore.label) != store
                    || AsmHelper.nextReal(toTail.label) != tail) {
                continue;
            }
            return new LocalLongFlow(insns.get(i), tail, store.var, encrypted.get() ^ key.get());
        }
        return null;
    }

    private static Tail findTail(TransformContext context, ClassNode owner, MethodNode method) {
        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        for (int i = 0; i + 15 < insns.size(); i++) {
            Optional<Long> key = AsmHelper.longValue(insns.get(i));
            if (key.isEmpty()
                    || !(insns.get(i + 1) instanceof VarInsnNode store)
                    || store.getOpcode() != LSTORE) {
                continue;
            }
            Optional<Long> encrypted = AsmHelper.longValue(insns.get(i + 2));
            if (encrypted.isEmpty()
                    || AsmHelper.intValue(insns.get(i + 3)).orElse(0) != -1
                    || !(insns.get(i + 4) instanceof JumpInsnNode toHandler)
                    || toHandler.getOpcode() != GOTO
                    || !(insns.get(i + 5) instanceof FieldInsnNode put)
                    || put.getOpcode() != PUTSTATIC
                    || !put.owner.equals(owner.name)
                    || !put.desc.equals("J")
                    || context.isFieldExcluded(put.owner, put.name, put.desc)
                    || !(insns.get(i + 6) instanceof JumpInsnNode toEnd)
                    || toEnd.getOpcode() != GOTO) {
                continue;
            }
            Optional<Long> repeatedKey = AsmHelper.longValue(insns.get(i + 9));
            if (insns.get(i + 7).getOpcode() != DUP_X2
                    || insns.get(i + 8).getOpcode() != POP
                    || repeatedKey.isEmpty()
                    || !repeatedKey.get().equals(key.get())
                    || insns.get(i + 10).getOpcode() != LXOR
                    || insns.get(i + 11).getOpcode() != DUP2_X1
                    || insns.get(i + 12).getOpcode() != POP2
                    || insns.get(i + 13).getOpcode() != POP
                    || !(insns.get(i + 14) instanceof JumpInsnNode toPut)
                    || toPut.getOpcode() != GOTO
                    || insns.get(i + 15).getOpcode() != RETURN) {
                continue;
            }
            if (AsmHelper.nextReal(toHandler.label) != insns.get(i + 7)
                    || AsmHelper.nextReal(toPut.label) != put
                    || AsmHelper.nextReal(toEnd.label) != insns.get(i + 15)) {
                continue;
            }
            return new Tail(insns.get(i), insns.get(i + 15), put, encrypted.get() ^ key.get());
        }
        return null;
    }

    private static MethodNode copyMethod(MethodNode method) {
        MethodNode copy = new MethodNode(ASM9, method.access, method.name, method.desc,
                method.signature, method.exceptions == null ? null : method.exceptions.toArray(String[]::new));
        method.accept(copy);
        return copy;
    }

    private static MethodNode findClinit(ClassNode owner) {
        for (MethodNode method : owner.methods) {
            if (method.name.equals("<clinit>") && method.desc.equals("()V")) {
                return method;
            }
        }
        return null;
    }

    private record Tail(AbstractInsnNode start, AbstractInsnNode end, FieldInsnNode field, long value) {
    }

    private record LocalLongFlow(AbstractInsnNode start, AbstractInsnNode tail, int local, long value) {
    }
}
