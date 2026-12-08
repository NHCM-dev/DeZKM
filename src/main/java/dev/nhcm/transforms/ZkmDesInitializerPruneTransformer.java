package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.analysis.PureStaticArrayEvaluator;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.ConstantDynamic;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.IincInsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.LookupSwitchInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;
import org.objectweb.asm.tree.TryCatchBlockNode;
import org.objectweb.asm.tree.TypeInsnNode;
import org.objectweb.asm.tree.VarInsnNode;
import org.objectweb.asm.tree.analysis.Analyzer;
import org.objectweb.asm.tree.analysis.AnalyzerException;
import org.objectweb.asm.tree.analysis.Frame;
import org.objectweb.asm.tree.analysis.SourceInterpreter;
import org.objectweb.asm.tree.analysis.SourceValue;

import java.util.ArrayList;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;

/** Cuts DES pool-building regions after their generated fields have become dead. */
public final class ZkmDesInitializerPruneTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-des-initializer-prune";
    }

    @Override
    public int transform(TransformContext context) {
        if (!context.options().closedWorld) {
            return 0;
        }
        int removed = 0;
        for (JarClass jarClass : context.classes()) {
            ClassNode owner = jarClass.node();
            MethodNode original = context.findMethod(owner.name, "<clinit>", "()V").orElse(null);
            if (original == null || context.isMethodExcluded(owner, original)
                    || !context.hasGeneratedDes(owner.name) || !containsMarker(original)) {
                continue;
            }
            MethodNode copy = new MethodNode(ASM9, original.access, original.name, original.desc, null, null);
            original.accept(copy);
            List<MethodNode> decoders = new ArrayList<>();
            int changes = 0;
            while (pruneOne(context, owner, copy, decoders)) {
                changes++;
            }
            if (changes != 0 && BytecodeValidator.validateMethod(owner, copy).isEmpty()) {
                owner.methods.set(owner.methods.indexOf(original), copy);
                decoders.forEach(method -> context.markGeneratedHelper(owner.name, method));
                removed += changes;
            }
        }
        if (removed != 0 && context.options().verbose) {
            context.note("ZKM DES initializers: removed " + removed + " unused pool-building regions.");
        }
        return removed;
    }

    private static boolean containsMarker(MethodNode method) {
        for (AbstractInsnNode instruction : method.instructions) {
            if (isDesMarker(instruction)) {
                return true;
            }
        }
        return false;
    }

    private static boolean pruneOne(TransformContext context, ClassNode owner, MethodNode method,
                                    List<MethodNode> decoders) {
        AbstractInsnNode[] insns = method.instructions.toArray();
        Map<AbstractInsnNode, Integer> positions = new IdentityHashMap<>();
        Frame<SourceValue>[] frames;
        try {
            frames = new Analyzer<>(new SourceInterpreter()).analyze(owner.name, method);
        } catch (AnalyzerException | RuntimeException ignored) {
            return false;
        }
        for (int i = 0; i < insns.length; i++) {
            positions.put(insns[i], i);
        }

        for (int start = 0; start < insns.length; start++) {
            if (!isDesMarker(insns[start]) || !emptyStack(frames[start])) {
                continue;
            }
            boolean sawDecrypt = false;
            List<MethodNode> usedDecoders = new ArrayList<>();
            for (int end = start; end < insns.length; end++) {
                AbstractInsnNode insn = insns[end];
                MethodNode decoder = insn instanceof MethodInsnNode call ? findDecoder(owner, call) : null;
                if (decoder != null && context.isMethodExcluded(owner, decoder)) {
                    decoder = null;
                }
                if (decoder != null) {
                    usedDecoders.add(decoder);
                }
                if (!allowed(owner.name, insn, decoder != null)
                        || insn instanceof FieldInsnNode field && (context.isFieldExcluded(field.owner, field.name, field.desc)
                            || owner.fields.stream().noneMatch(declaration -> declaration.name.equals(field.name)
                                && declaration.desc.equals(field.desc) && (declaration.access & ACC_VOLATILE) == 0))) {
                    if (sawDecrypt) {
                        for (int boundary = end; boundary > start; boundary--) {
                            if (insns[boundary].getOpcode() < 0 || !emptyStack(frames[boundary])) {
                                continue;
                            }
                            if (safeRegion(method, insns, start, boundary, positions, frames)) {
                                int regionStart = start;
                                int regionEnd = boundary;
                                method.tryCatchBlocks.removeIf(block -> enclosed(block, regionStart, regionEnd, positions));
                                AsmHelper.removeInclusive(method.instructions, insns[start], insns[boundary - 1]);
                                decoders.addAll(usedDecoders);
                                return true;
                            }
                        }
                    }
                    break;
                }
                if (insn instanceof MethodInsnNode call && call.owner.equals("javax/crypto/Cipher")
                        && call.name.equals("doFinal")) {
                    sawDecrypt = true;
                }
            }
        }
        return false;
    }

    private static boolean safeRegion(MethodNode method, AbstractInsnNode[] insns, int start, int end,
                                      Map<AbstractInsnNode, Integer> positions, Frame<SourceValue>[] frames) {
        boolean sawDecrypt = false;
        for (int i = 0; i < insns.length; i++) {
            AbstractInsnNode insn = insns[i];
            boolean inside = i >= start && i < end;
            if (insn instanceof JumpInsnNode jump && !validEdge(jump.label, inside, start, end, positions)
                    || insn instanceof LookupSwitchInsnNode lookup
                        && !validSwitch(lookup.dflt, lookup.labels, inside, start, end, positions)
                    || insn instanceof TableSwitchInsnNode table
                        && !validSwitch(table.dflt, table.labels, inside, start, end, positions)) {
                return false;
            }
            Frame<SourceValue> frame = frames[i];
            if (frame != null && (insn instanceof VarInsnNode || insn instanceof IincInsnNode)) {
                int variable = insn instanceof VarInsnNode local ? local.var : ((IincInsnNode) insn).var;
                int opcode = insn.getOpcode();
                boolean refInside = inside && opcode == ALOAD;
                boolean liveOut = !inside && (opcode >= ILOAD && opcode <= ALOAD || opcode == IINC);
                if ((refInside || liveOut) && variable < frame.getLocals()) {
                    var producers = frame.getLocal(variable).insns;
                    if (refInside && (producers.isEmpty()
                            || producers.stream().anyMatch(source -> !inRegion(positions.get(source), start, end)))
                            || liveOut && producers.stream().anyMatch(source -> inRegion(positions.get(source), start, end))) {
                        return false;
                    }
                }
            }
            if (inside && insn instanceof MethodInsnNode call
                    && call.owner.equals("javax/crypto/Cipher") && call.name.equals("doFinal")) {
                sawDecrypt = true;
            }
        }
        for (TryCatchBlockNode block : method.tryCatchBlocks) {
            int protectedStart = positions.get(block.start);
            int protectedEnd = positions.get(block.end);
            if ((protectedStart < end && protectedEnd > start
                    || inRegion(positions.get(block.handler), start, end))
                    && !enclosed(block, start, end, positions)) {
                return false;
            }
        }
        return sawDecrypt;
    }

    private static boolean enclosed(TryCatchBlockNode block, int start, int end,
                                    Map<AbstractInsnNode, Integer> positions) {
        return positions.get(block.start) >= start && positions.get(block.end) <= end
                && inRegion(positions.get(block.handler), start, end);
    }

    private static boolean validSwitch(LabelNode fallback, List<LabelNode> labels, boolean inside,
                                       int start, int end,
                                       Map<AbstractInsnNode, Integer> positions) {
        return validEdge(fallback, inside, start, end, positions)
                && labels.stream().allMatch(label -> validEdge(label, inside, start, end, positions));
    }

    private static boolean validEdge(LabelNode label, boolean inside, int start, int end,
                                     Map<AbstractInsnNode, Integer> positions) {
        Integer target = positions.get(AsmHelper.nextReal(label));
        return target != null && (inRegion(target, start, end) == inside || inside && target == end);
    }

    private static boolean inRegion(Integer position, int start, int end) {
        return position != null && position >= start && position < end;
    }

    private static boolean emptyStack(Frame<?> frame) {
        return frame != null && frame.getStackSize() == 0;
    }

    private static boolean isDesMarker(AbstractInsnNode instruction) {
        return instruction instanceof LdcInsnNode ldc
                && ("DES/CBC/PKCS5Padding".equals(ldc.cst) || "DES/CBC/NoPadding".equals(ldc.cst))
                && AsmHelper.nextReal(instruction) instanceof MethodInsnNode call
                && call.owner.equals("javax/crypto/Cipher") && call.name.equals("getInstance");
    }

    private static boolean allowed(String owner, AbstractInsnNode insn, boolean decoder) {
        if (insn instanceof MethodInsnNode call) {
            return decoder || PureStaticArrayEvaluator.isDesPoolCall(call)
                    || switch (call.owner + "." + call.name + call.desc) {
                case "java/lang/String.intern()Ljava/lang/String;",
                     "java/lang/String.charAt(I)C",
                     "java/lang/String.toCharArray()[C",
                     "java/lang/String.<init>([C)V",
                     "java/lang/Integer.valueOf(I)Ljava/lang/Integer;",
                     "java/lang/Integer.intValue()I" -> true;
                default -> false;
            };
        }
        if (insn instanceof FieldInsnNode field) {
            return insn.getOpcode() == GETSTATIC && field.owner.equals(owner)
                    && field.desc.length() == 1 && "ZBCSIJFD".contains(field.desc);
        }
        if (insn instanceof TypeInsnNode allocation && allocation.getOpcode() == NEW) {
            return allocation.desc.equals("javax/crypto/spec/DESKeySpec")
                    || allocation.desc.equals("javax/crypto/spec/IvParameterSpec")
                    || allocation.desc.equals("java/lang/String");
        }
        int opcode = insn.getOpcode();
        return !(insn instanceof InvokeDynamicInsnNode || insn instanceof LdcInsnNode ldc && ldc.cst instanceof ConstantDynamic)
                && !(opcode >= IRETURN && opcode <= RETURN) && opcode != ATHROW && opcode != MONITORENTER
                && opcode != MONITOREXIT && opcode != JSR && opcode != RET;
    }

    private static MethodNode findDecoder(ClassNode owner, MethodInsnNode call) {
        if (call.getOpcode() != INVOKESTATIC || !call.owner.equals(owner.name)
                || !call.desc.equals("([B)Ljava/lang/String;")) {
            return null;
        }
        for (MethodNode method : owner.methods) {
            if (!method.name.equals(call.name) || !method.desc.equals(call.desc)
                    || (method.access & (ACC_NATIVE | ACC_SYNCHRONIZED | ACC_ABSTRACT)) != 0
                    || method.tryCatchBlocks != null && !method.tryCatchBlocks.isEmpty()) {
                continue;
            }
            boolean construct = false;
            boolean readsByte = false;
            for (AbstractInsnNode instruction : method.instructions) {
                if (instruction instanceof MethodInsnNode inner && inner.getOpcode() == INVOKESPECIAL
                        && inner.owner.equals("java/lang/String") && inner.name.equals("<init>")
                        && inner.desc.equals("([CII)V")) {
                    construct = true;
                } else if (instruction instanceof FieldInsnNode || !allowed(owner.name, instruction, false)
                        && instruction.getOpcode() != ARETURN) {
                    return null;
                }
                readsByte |= instruction.getOpcode() == BALOAD;
            }
            return construct && readsByte ? method : null;
        }
        return null;
    }
}
