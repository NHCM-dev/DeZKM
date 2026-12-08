package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.analysis.PureStaticArrayEvaluator;
import dev.nhcm.analysis.ReferenceCounter;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.eval.ConstantInterpreter;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ValueResolver;
import org.objectweb.asm.ConstantDynamic;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.IincInsnNode;
import org.objectweb.asm.tree.FrameNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.IntInsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.LookupSwitchInsnNode;
import org.objectweb.asm.tree.LineNumberNode;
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
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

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
        int restoredFields = 0;
        ReferenceCounter.Usage usage = ReferenceCounter.scan(context);
        for (JarClass jarClass : context.classes()) {
            ClassNode owner = jarClass.node();
            if (context.isClassExcluded(owner)) {
                continue;
            }
            MethodNode original = context.findMethod(owner.name, "<clinit>", "()V").orElse(null);
            if (!context.hasGeneratedDes(owner.name) && !usesZkmDecoder(context, owner, original)) {
                continue;
            }
            if (context.options().decryptStrings) {
                for (MethodNode method : owner.methods) {
                    if (!context.isMethodExcluded(owner, method) && isZkmByteDecoder(owner.name, method)) {
                        context.markGeneratedHelper(owner.name, method);
                    }
                }
            }
            if (original == null || context.isMethodExcluded(owner, original)
                    || !containsMarker(original)) {
                continue;
            }
            MethodNode copy = new MethodNode(ASM9, original.access, original.name, original.desc, null, null);
            original.accept(copy);
            List<MethodNode> decoders = new ArrayList<>();
            int changes = 0;
            int materialized = 0;
            Map<String, Object> constants = new HashMap<>();
            for (var field : owner.fields) {
                if ((field.access & (ACC_STATIC | ACC_VOLATILE)) == ACC_STATIC && field.value != null
                        && usage.fieldWrites(owner.name, field.name, field.desc) == 0) {
                    constants.put(field.name + ":" + field.desc, field.value);
                }
            }
            int count;
            while ((count = pruneOne(context, owner, copy, constants, decoders)) >= 0) {
                changes++;
                materialized += count;
            }
            if (changes != 0 && BytecodeValidator.validateMethod(owner, copy).isEmpty()) {
                owner.methods.set(owner.methods.indexOf(original), copy);
                decoders.forEach(method -> context.markGeneratedHelper(owner.name, method));
                removed += changes;
                restoredFields += materialized;
            }
        }
        if (removed != 0 && context.options().verbose) {
            context.note("ZKM DES initializers: replaced " + removed + " pool-building regions and "
                    + "materialized " + restoredFields + " static assignments.");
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

    private static boolean usesZkmDecoder(TransformContext context, ClassNode owner, MethodNode method) {
        if (method == null || context.isMethodExcluded(owner, method) || !containsMarker(method)) {
            return false;
        }
        for (AbstractInsnNode insn : method.instructions) {
            if (insn instanceof MethodInsnNode call) {
                MethodNode decoder = findDecoder(owner, call);
                if (decoder != null && !context.isMethodExcluded(owner, decoder)) {
                    return true;
                }
            }
        }
        return false;
    }

    private static int pruneOne(TransformContext context, ClassNode owner, MethodNode method,
                                Map<String, Object> constants, List<MethodNode> decoders) {
        AbstractInsnNode[] insns = method.instructions.toArray();
        Map<AbstractInsnNode, Integer> positions = new IdentityHashMap<>();
        Frame<SourceValue>[] frames;
        try {
            frames = new Analyzer<>(new SourceInterpreter()).analyze(owner.name, method);
        } catch (AnalyzerException | RuntimeException ignored) {
            return -1;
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
                boolean staticWrite = insn instanceof FieldInsnNode field && isAllowedWrite(context, owner.name, field);
                if ((!staticWrite && !allowed(owner.name, insn, decoder != null))
                        || insn instanceof FieldInsnNode field && (context.isFieldExcluded(field.owner, field.name, field.desc)
                            || owner.fields.stream().noneMatch(declaration -> declaration.name.equals(field.name)
                                && declaration.desc.equals(field.desc) && (declaration.access & ACC_VOLATILE) == 0))) {
                    if (sawDecrypt) {
                        for (int boundary = end; boundary > start; boundary--) {
                            if (insns[boundary].getOpcode() < 0 || !emptyStack(frames[boundary])) {
                                continue;
                            }
                            if (safeRegion(method, insns, start, boundary, positions, frames)) {
                                Map<String, Object> writes = materialize(
                                        context, owner, method, insns, positions, start, boundary, constants, usedDecoders);
                                if (writes == null) {
                                    continue;
                                }
                                int regionStart = start;
                                int regionEnd = boundary;
                                method.tryCatchBlocks.removeIf(block -> enclosed(block, regionStart, regionEnd, positions));
                                method.instructions.insertBefore(insns[start], emitAssignments(owner.name, writes));
                                AsmHelper.removeInclusive(method.instructions, insns[start], insns[boundary - 1]);
                                decoders.addAll(usedDecoders);
                                return writes.size();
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
        return -1;
    }

    private static boolean isAllowedWrite(TransformContext context, String owner, FieldInsnNode field) {
        if (field.getOpcode() != PUTSTATIC || !field.owner.equals(owner)) {
            return false;
        }
        return switch (field.desc) {
            case "Ljava/lang/String;", "[Ljava/lang/String;" -> context.options().decryptStrings;
            case "I", "J", "[I", "[J" -> context.options().decryptNumbers;
            default -> false;
        };
    }

    private static Map<String, Object> materialize(TransformContext context, ClassNode owner, MethodNode method,
                                                   AbstractInsnNode[] insns, Map<AbstractInsnNode, Integer> positions,
                                                   int start, int end, Map<String, Object> constants,
                                                   List<MethodNode> decoders) {
        boolean writes = false;
        for (int i = start; i < end; i++) {
            if (insns[i].getOpcode() == PUTSTATIC) {
                writes = true;
                break;
            }
        }
        if (!writes) {
            return Map.of();
        }
        var frame = ValueResolver.analyzeNumericStack(context, owner.name, method).get(insns[start]);
        Map<Integer, Number> locals = new HashMap<>();
        if (frame != null) {
            for (int slot = 0; slot < frame.getLocals(); slot++) {
                Number value = ValueResolver.numericLocalValue(frame, slot);
                if (value != null) {
                    locals.put(slot, value);
                }
            }
        }

        LabelNode entry = new LabelNode();
        LabelNode exit = new LabelNode();
        Map<LabelNode, LabelNode> labels = new IdentityHashMap<>();
        for (int i = 0; i < insns.length; i++) {
            if (insns[i] instanceof LabelNode label) {
                Integer next = positions.get(AsmHelper.nextReal(label));
                if (next != null && next == end) {
                    labels.put(label, exit);
                } else if (i >= start && i < end) {
                    labels.put(label, new LabelNode());
                } else if (next != null && next == start) {
                    labels.put(label, entry);
                }
            }
        }
        MethodNode fragment = new MethodNode(ASM9, ACC_STATIC, "<clinit>", "()V", null, null);
        fragment.maxLocals = method.maxLocals;
        fragment.instructions.add(entry);
        for (int i = start; i < end; i++) {
            if (!(insns[i] instanceof FrameNode) && !(insns[i] instanceof LineNumberNode)
                    && (!(insns[i] instanceof LabelNode label) || labels.get(label) != exit)) {
                fragment.instructions.add(insns[i].clone(labels));
            }
        }
        fragment.instructions.add(exit);
        fragment.instructions.add(new InsnNode(RETURN));
        return ConstantInterpreter.evaluateDesRegion(context, owner, fragment, locals, constants,
                Set.copyOf(decoders)).orElse(null);
    }

    private static InsnList emitAssignments(String owner, Map<String, Object> values) {
        InsnList result = new InsnList();
        for (Map.Entry<String, Object> assignment : values.entrySet()) {
            int delimiter = assignment.getKey().lastIndexOf(':');
            Object value = assignment.getValue();
            if (value == null) {
                result.add(new InsnNode(ACONST_NULL));
            } else if (!value.getClass().isArray()) {
                result.add(AsmHelper.pushConstant(value));
            } else {
                int length = java.lang.reflect.Array.getLength(value);
                result.add(AsmHelper.pushConstant(length));
                int store;
                if (value instanceof String[]) {
                    result.add(new TypeInsnNode(ANEWARRAY, "java/lang/String"));
                    store = AASTORE;
                } else {
                    result.add(new IntInsnNode(NEWARRAY, value instanceof long[] ? T_LONG : T_INT));
                    store = value instanceof long[] ? LASTORE : IASTORE;
                }
                for (int index = 0; index < length; index++) {
                    Object element = java.lang.reflect.Array.get(value, index);
                    if (element != null) {
                        result.add(new InsnNode(DUP));
                        result.add(AsmHelper.pushConstant(index));
                        result.add(AsmHelper.pushConstant(element));
                        result.add(new InsnNode(store));
                    }
                }
            }
            result.add(new FieldInsnNode(PUTSTATIC, owner, assignment.getKey().substring(0, delimiter),
                    assignment.getKey().substring(delimiter + 1)));
        }
        return result;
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
                     "java/lang/String.substring(I)Ljava/lang/String;",
                     "java/lang/String.<init>([C)V",
                     "java/lang/String.<init>([BLjava/lang/String;)V",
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
            if (method.name.equals(call.name) && method.desc.equals(call.desc) && isZkmByteDecoder(owner.name, method)) {
                return method;
            }
        }
        return null;
    }

    private static boolean isZkmByteDecoder(String owner, MethodNode method) {
        if (!method.desc.equals("([B)Ljava/lang/String;") || (method.access & ACC_STATIC) == 0
                || (method.access & (ACC_NATIVE | ACC_SYNCHRONIZED | ACC_ABSTRACT)) != 0
                || method.tryCatchBlocks != null && !method.tryCatchBlocks.isEmpty()) {
            return false;
        }
        boolean construct = false;
        int byteLoads = 0;
        Set<Integer> constants = new java.util.HashSet<>();
        for (AbstractInsnNode instruction : method.instructions) {
            if (instruction instanceof MethodInsnNode inner && inner.getOpcode() == INVOKESPECIAL
                    && inner.owner.equals("java/lang/String") && inner.name.equals("<init>")
                    && inner.desc.equals("([CII)V")) {
                construct = true;
            } else if (instruction instanceof FieldInsnNode || !allowed(owner, instruction, false)
                    && instruction.getOpcode() != ARETURN) {
                return false;
            }
            if (instruction.getOpcode() == BALOAD) {
                byteLoads++;
            }
            AsmHelper.intValue(instruction).ifPresent(constants::add);
        }
        return construct && byteLoads >= 3 && constants.containsAll(Set.of(192, 224, 63, 255));
    }
}
