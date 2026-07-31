package dev.nhcm.transforms;

import dev.nhcm.analysis.ReferenceCounter;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LookupSwitchInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;
import org.objectweb.asm.tree.TryCatchBlockNode;
import org.objectweb.asm.tree.VarInsnNode;
import org.objectweb.asm.tree.analysis.Analyzer;
import org.objectweb.asm.tree.analysis.AnalyzerException;
import org.objectweb.asm.tree.analysis.Frame;
import org.objectweb.asm.tree.analysis.SourceInterpreter;
import org.objectweb.asm.tree.analysis.SourceValue;

import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Set;

/**
 * Finds ZKM's mutually guarded integer sentinels. These fields start at the JVM
 * default zero and can only be written on a path guarded by another non-zero
 * sentinel in the same closed set, so zero is an inductive invariant.
 */
public final class ZkmControlFieldTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-control-fields";
    }

    @Override
    public int transform(TransformContext context) {
        ReferenceCounter.Usage usage = ReferenceCounter.scan(context);
        Map<String, Candidate> candidates = collectCandidates(context, usage);
        if (candidates.isEmpty()) {
            return 0;
        }
        if (context.options().debug) {
            context.log().debug("ZKM control-field candidates: " + candidates.keySet());
        }

        boolean changed;
        do {
            changed = false;
            Iterator<Map.Entry<String, Candidate>> iterator = candidates.entrySet().iterator();
            while (iterator.hasNext()) {
                Candidate candidate = iterator.next().getValue();
                if (!allWritesGuarded(context, candidate, candidates.keySet())) {
                    iterator.remove();
                    changed = true;
                }
            }
        } while (changed && !candidates.isEmpty());

        if (candidates.isEmpty()) {
            return 0;
        }

        int replacements = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof FieldInsnNode field)
                            || field.getOpcode() != GETSTATIC
                            || !candidates.containsKey(fieldKey(field.owner, field.name, field.desc))
                            || context.isFieldExcluded(field.owner, field.name, field.desc)) {
                        continue;
                    }
                    method.instructions.set(field, new InsnNode(ICONST_0));
                    replacements++;
                }
            }
        }

        for (Candidate candidate : candidates.values()) {
            context.markZkmArtifactField(candidate.owner, candidate.name, candidate.desc);
            context.knownValues().putStatic(candidate.owner, candidate.name, candidate.desc, 0);
        }
        if (context.options().verbose) {
            context.note("ZKM control fields: proved " + candidates.size()
                    + " mutually guarded zero sentinels and replaced " + replacements + " reads.");
        }
        return replacements;
    }

    private static Map<String, Candidate> collectCandidates(TransformContext context,
                                                             ReferenceCounter.Usage usage) {
        Map<String, Candidate> result = new LinkedHashMap<>();
        for (JarClass jarClass : context.classes()) {
            ClassNode owner = jarClass.node();
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (FieldNode field : owner.fields) {
                if ((field.access & ACC_STATIC) == 0
                        || (field.access & ACC_FINAL) != 0
                        || !field.desc.equals("I")
                        || field.value != null
                        || field.name.length() > 2
                        || context.isFieldExcluded(owner, field)
                        || hasClinitWrite(owner, field)) {
                    continue;
                }
                int reads = usage.fieldReads(owner.name, field.name, field.desc);
                int writes = usage.fieldWrites(owner.name, field.name, field.desc);
                if (reads < 2 || writes > 8) {
                    continue;
                }
                Candidate candidate = new Candidate(owner.name, field.name, field.desc);
                result.put(fieldKey(owner.name, field.name, field.desc), candidate);
            }
        }
        return result;
    }

    private static boolean hasClinitWrite(ClassNode owner, FieldNode field) {
        for (MethodNode method : owner.methods) {
            if (!method.name.equals("<clinit>") || !method.desc.equals("()V")) {
                continue;
            }
            for (AbstractInsnNode insn : method.instructions.toArray()) {
                if (insn instanceof FieldInsnNode write
                        && write.getOpcode() == PUTSTATIC
                        && write.owner.equals(owner.name)
                        && write.name.equals(field.name)
                        && write.desc.equals(field.desc)) {
                    return true;
                }
            }
        }
        return false;
    }

    private static boolean allWritesGuarded(TransformContext context,
                                            Candidate candidate,
                                            Set<String> candidates) {
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (insn instanceof FieldInsnNode write
                            && write.getOpcode() == PUTSTATIC
                            && write.owner.equals(candidate.owner)
                            && write.name.equals(candidate.name)
                            && write.desc.equals(candidate.desc)
                            && !isGuardedWrite(context, jarClass.node().name, method, write, candidates)) {
                        if (context.options().debug) {
                            context.log().debug("Rejected ZKM control field " + candidate.owner + "."
                                    + candidate.name + candidate.desc + ": unguarded write in "
                                    + jarClass.node().name + "." + method.name + method.desc);
                        }
                        return false;
                    }
                }
            }
        }
        return true;
    }

    private static boolean isGuardedWrite(TransformContext context,
                                          String owner,
                                          MethodNode method,
                                          FieldInsnNode write,
                                          Set<String> candidates) {
        AbstractInsnNode[] insns = method.instructions.toArray();
        Map<AbstractInsnNode, Integer> indexes = new HashMap<>();
        for (int i = 0; i < insns.length; i++) {
            indexes.put(insns[i], i);
        }
        Integer writeIndex = indexes.get(write);
        if (writeIndex == null) {
            return false;
        }

        Frame<SourceValue>[] frames;
        try {
            frames = new Analyzer<>(new SourceInterpreter()).analyze(owner, method);
        } catch (AnalyzerException | RuntimeException ignored) {
            return false;
        }
        Set<LabelNode> entryTargets = branchTargets(method);

        for (int i = writeIndex - 1; i >= 0 && i >= writeIndex - 80; i--) {
            if (!(insns[i] instanceof JumpInsnNode jump)
                    || jump.getOpcode() != IFEQ
                    || indexes.getOrDefault(jump.label, -1) <= writeIndex) {
                continue;
            }
            boolean externalEntry = hasExternalEntry(insns, i + 1, writeIndex, entryTargets);
            Frame<SourceValue> frame = frames[i];
            if (frame == null || frame.getStackSize() < 1) {
                continue;
            }
            SourceValue source = frame.getStack(frame.getStackSize() - 1);
            String guard = candidateSource(source, frames, indexes, new HashSet<>());
            if (context.options().debug) {
                context.log().debug("Control write guard " + owner + "." + method.name + method.desc
                        + " jump=" + i + " write=" + writeIndex + " guard=" + guard
                        + " externalEntry=" + externalEntry + " sources=" + source.insns.size());
            }
            if (!externalEntry && guard != null && candidates.contains(guard)) {
                return true;
            }
        }
        return false;
    }

    private static String candidateSource(SourceValue source,
                                          Frame<SourceValue>[] frames,
                                          Map<AbstractInsnNode, Integer> indexes,
                                          Set<AbstractInsnNode> visited) {
        String result = null;
        for (AbstractInsnNode producer : source.insns) {
            if (!visited.add(producer)) {
                continue;
            }
            if (!(producer instanceof FieldInsnNode field) || field.getOpcode() != GETSTATIC) {
                if (producer instanceof VarInsnNode load && load.getOpcode() == ILOAD) {
                    Integer index = indexes.get(load);
                    Frame<SourceValue> frame = index == null ? null : frames[index];
                    if (frame != null && load.var < frame.getLocals()) {
                        String localSource = candidateSource(
                                frame.getLocal(load.var), frames, indexes, visited);
                        if (localSource == null) {
                            localSource = lexicalStoreSource(load, frames, indexes, visited);
                        }
                        if (localSource != null) {
                            if (result != null && !result.equals(localSource)) {
                                return null;
                            }
                            result = localSource;
                        }
                    }
                }
                continue;
            }
            String key = fieldKey(field.owner, field.name, field.desc);
            if (result != null && !result.equals(key)) {
                return null;
            }
            result = key;
        }
        return result;
    }

    private static String lexicalStoreSource(VarInsnNode load,
                                             Frame<SourceValue>[] frames,
                                             Map<AbstractInsnNode, Integer> indexes,
                                             Set<AbstractInsnNode> visited) {
        int inspected = 0;
        for (AbstractInsnNode cursor = load.getPrevious();
             cursor != null && inspected < 80;
             cursor = cursor.getPrevious()) {
            if (cursor.getOpcode() >= 0) {
                inspected++;
            }
            if (cursor instanceof JumpInsnNode
                    || cursor instanceof TableSwitchInsnNode
                    || cursor instanceof LookupSwitchInsnNode
                    || cursor instanceof LabelNode) {
                return null;
            }
            if (!(cursor instanceof VarInsnNode variable) || variable.var != load.var) {
                continue;
            }
            if (variable.getOpcode() != ISTORE) {
                return null;
            }
            Integer index = indexes.get(variable);
            Frame<SourceValue> frame = index == null ? null : frames[index];
            if (frame == null || frame.getStackSize() < 1) {
                return null;
            }
            return candidateSource(frame.getStack(frame.getStackSize() - 1),
                    frames, indexes, visited);
        }
        return null;
    }

    private static boolean hasExternalEntry(AbstractInsnNode[] insns,
                                            int start,
                                            int end,
                                            Set<LabelNode> targets) {
        for (int i = start; i <= end; i++) {
            if (insns[i] instanceof LabelNode label && targets.contains(label)) {
                return true;
            }
        }
        return false;
    }

    private static Set<LabelNode> branchTargets(MethodNode method) {
        Set<LabelNode> targets = new HashSet<>();
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof JumpInsnNode jump) {
                targets.add(jump.label);
            } else if (insn instanceof TableSwitchInsnNode table) {
                targets.add(table.dflt);
                targets.addAll(table.labels);
            } else if (insn instanceof LookupSwitchInsnNode lookup) {
                targets.add(lookup.dflt);
                targets.addAll(lookup.labels);
            }
        }
        if (method.tryCatchBlocks != null) {
            for (TryCatchBlockNode block : method.tryCatchBlocks) {
                targets.add(block.handler);
            }
        }
        return targets;
    }

    private static String fieldKey(String owner, String name, String desc) {
        return owner + "." + name + ":" + desc;
    }

    private record Candidate(String owner, String name, String desc) {
    }
}
