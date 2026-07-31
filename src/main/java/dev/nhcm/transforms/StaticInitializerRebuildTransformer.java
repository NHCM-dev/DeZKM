package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ValueResolver;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.IntInsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.IincInsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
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

import java.lang.reflect.Array;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

public final class StaticInitializerRebuildTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "static-init-rebuild";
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
            Map<String, Assignment> assignments = collectRebuildableAssignments(context, jarClass.node(), clinit);
            if (assignments.isEmpty()) {
                if (!context.areStaticPoolsRebuilt(jarClass.node().name)) {
                    PartialPlan partial = collectPartialPlan(context, jarClass.node(), clinit);
                    if (partial != null && rebuildPartial(context, jarClass.node(), clinit, partial)) {
                        context.markStaticPoolsRebuilt(jarClass.node().name);
                        changes++;
                    }
                }
                continue;
            }
            if (isAlreadyRebuilt(clinit, assignments)) {
                continue;
            }
            rebuild(clinit, assignments);
            if (assignments.values().stream().anyMatch(assignment ->
                    context.isZkmArtifactField(
                            assignment.owner, assignment.name, assignment.desc))) {
                context.markStaticPoolsRebuilt(jarClass.node().name);
            }
            changes++;
        }
        return changes;
    }

    private Map<String, Assignment> collectRebuildableAssignments(TransformContext context, ClassNode owner, MethodNode clinit) {
        Map<String, Assignment> assignments = new LinkedHashMap<>();
        boolean sawPutstatic = false;
        for (AbstractInsnNode insn : clinit.instructions.toArray()) {
            if (insn instanceof InvokeDynamicInsnNode) {
                return reject(context, owner, "contains invokedynamic");
            }
            if (insn instanceof MethodInsnNode call) {
                Optional<SetterTarget> setter = staticSetter(context, owner, call);
                if (setter.isPresent()) {
                    SetterTarget target = setter.get();
                    AbstractInsnNode producerEnd = setterArgumentProducer(owner, clinit, call)
                            .orElse(AsmHelper.previousReal(call));
                    if (target.field.desc.startsWith("[")
                            && (isDirectArrayAllocation(producerEnd)
                            || producerEnd != null && producerEnd.getOpcode() == ACONST_NULL)
                            && hasKnownArtifactArray(context, owner)) {
                        context.markZkmArtifactField(
                                target.field.owner, target.field.name, target.field.desc);
                    }
                    Object value = assignmentValue(context, owner, target.field,
                            producerEnd);
                    if (value == null) {
                        return reject(context, owner, "unknown setter field "
                                + target.field.name + ":" + target.field.desc);
                    }
                    if (target.field.desc.startsWith("[") && hasKnownArtifactArray(context, owner)) {
                        context.markZkmArtifactField(
                                target.field.owner, target.field.name, target.field.desc);
                    }
                    assignments.put(target.field.name + ":" + target.field.desc,
                            new Assignment(target.field.owner, target.field.name,
                                    target.field.desc, value));
                    sawPutstatic = true;
                    continue;
                }
                if (!isSafeClinitCall(context, owner, call)) {
                    return reject(context, owner, "unsafe call "
                            + call.owner + "." + call.name + call.desc);
                }
            }
            if (!(insn instanceof FieldInsnNode field)) {
                continue;
            }
            if (field.getOpcode() == PUTSTATIC) {
                sawPutstatic = true;
                if (!field.owner.equals(owner.name)) {
                    return reject(context, owner, "writes external field "
                            + field.owner + "." + field.name + ":" + field.desc);
                }
                if (context.isFieldExcluded(field.owner, field.name, field.desc)) {
                    return reject(context, owner, "writes excluded field "
                            + field.name + ":" + field.desc);
                }
                Object value = assignmentValue(
                        context, owner, field, AsmHelper.previousReal(field));
                if (value == null) {
                    return reject(context, owner, "unknown field "
                            + field.name + ":" + field.desc);
                }
                assignments.put(field.name + ":" + field.desc,
                        new Assignment(field.owner, field.name, field.desc, value));
            } else if (field.getOpcode() == PUTSTATIC
                    || !isSafeClinitFieldRead(context, owner, field)) {
                return reject(context, owner, "unsafe field read "
                        + field.owner + "." + field.name + ":" + field.desc);
            }
        }
        boolean containsArray = assignments.values().stream()
                .anyMatch(assignment -> assignment.desc.startsWith("["));
        if (containsArray && assignments.values().stream().anyMatch(assignment ->
                !context.isZkmArtifactField(assignment.owner, assignment.name, assignment.desc))) {
            return reject(context, owner, "array initializer includes a non-artifact field");
        }
        return sawPutstatic ? assignments : Map.of();
    }

    private static PartialPlan collectPartialPlan(TransformContext context,
                                                  ClassNode owner,
                                                  MethodNode clinit) {
        if (!hasKnownArtifactArray(context, owner)) {
            return null;
        }

        Map<String, Assignment> assignments = new LinkedHashMap<>();
        AbstractInsnNode lastArtifactWrite = null;
        for (AbstractInsnNode insn : clinit.instructions.toArray()) {
            if (insn instanceof FieldInsnNode field
                    && field.getOpcode() == PUTSTATIC
                    && field.owner.equals(owner.name)
                    && context.isZkmArtifactField(field.owner, field.name, field.desc)) {
                Object value = assignmentValue(
                        context, owner, field, AsmHelper.previousReal(field));
                if (value == null) {
                    return rejectPartial(context, owner,
                            "unknown artifact field " + field.name + ":" + field.desc);
                }
                assignments.put(field.name + ":" + field.desc,
                        new Assignment(field.owner, field.name, field.desc, value));
                lastArtifactWrite = field;
                continue;
            }
            if (!(insn instanceof MethodInsnNode call)) {
                continue;
            }
            Optional<SetterTarget> setter = staticSetter(context, owner, call);
            if (setter.isEmpty()) {
                continue;
            }
            FieldInsnNode field = setter.get().field;
            AbstractInsnNode producer = setterArgumentProducer(owner, clinit, call)
                    .orElse(AsmHelper.previousReal(call));
            if (field.desc.startsWith("[")
                    && (isDirectArrayAllocation(producer)
                    || producer != null && producer.getOpcode() == ACONST_NULL)) {
                context.markZkmArtifactField(field.owner, field.name, field.desc);
            }
            if (!context.isZkmArtifactField(field.owner, field.name, field.desc)) {
                continue;
            }
            Object value = assignmentValue(context, owner, field, producer);
            if (value == null) {
                return rejectPartial(context, owner,
                        "unknown artifact setter field " + field.name + ":" + field.desc);
            }
            assignments.put(field.name + ":" + field.desc,
                    new Assignment(field.owner, field.name, field.desc, value));
            lastArtifactWrite = call;
        }
        if (assignments.isEmpty() || lastArtifactWrite == null) {
            return rejectPartial(context, owner, "no rebuildable artifact writes");
        }

        AbstractInsnNode[] instructions = clinit.instructions.toArray();
        Map<AbstractInsnNode, Integer> indexes = instructionIndexes(instructions);
        AbstractInsnNode boundary = partialBoundary(lastArtifactWrite, indexes);
        if (boundary == null) {
            return rejectPartial(context, owner, "artifact write has no suffix boundary");
        }
        int boundaryIndex = indexes.getOrDefault(boundary, -1);
        if (boundaryIndex < 0 || !prefixHasOnlyZkmEffects(
                context, owner, clinit, instructions, indexes, boundaryIndex)) {
            return rejectPartial(context, owner,
                    "prefix contains an effect outside proven ZKM pools");
        }

        Frame<SourceValue>[] frames;
        try {
            frames = new Analyzer<>(new SourceInterpreter()).analyze(owner.name, clinit);
        } catch (AnalyzerException | RuntimeException ignored) {
            return rejectPartial(context, owner, "source analysis failed");
        }
        int frameIndex = firstExecutableIndex(instructions, boundaryIndex);
        if (frameIndex < 0 || frames[frameIndex] == null || frames[frameIndex].getStackSize() != 0) {
            return rejectPartial(context, owner, "suffix boundary is unreachable or has a non-empty stack");
        }

        List<TryCatchBlockNode> suffixTryCatch = suffixTryCatchBlocks(
                clinit, indexes, boundaryIndex);
        if (suffixTryCatch == null) {
            return rejectPartial(context, owner,
                    "a try/catch block crosses the pool/business boundary");
        }
        if (hasSuffixEdgeToPrefix(clinit, instructions, indexes, boundaryIndex)) {
            return rejectPartial(context, owner,
                    "the business suffix branches back into the pool prefix");
        }
        Map<VarInsnNode, Object> localReplacements = suffixLocalReplacements(
                context, clinit, instructions, indexes, frames, boundaryIndex);
        if (localReplacements == null) {
            return rejectPartial(context, owner,
                    "a business-suffix local depends on a non-constant prefix value");
        }
        return new PartialPlan(assignments, boundary, localReplacements, suffixTryCatch);
    }

    private static AbstractInsnNode partialBoundary(
            AbstractInsnNode lastArtifactWrite,
            Map<AbstractInsnNode, Integer> indexes) {
        AbstractInsnNode next = lastArtifactWrite.getNext();
        AbstractInsnNode nextReal = AsmHelper.nextReal(lastArtifactWrite);
        if (!(nextReal instanceof JumpInsnNode jump)
                || jump.getOpcode() != GOTO) {
            return next;
        }
        int jumpIndex = indexes.getOrDefault(jump, -1);
        int targetIndex = indexes.getOrDefault(jump.label, -1);
        return jumpIndex >= 0 && targetIndex > jumpIndex ? jump.label : next;
    }

    private static PartialPlan rejectPartial(TransformContext context,
                                             ClassNode owner,
                                             String reason) {
        if (context.options().debug) {
            context.log().debug("partial static-init-rebuild skipped "
                    + owner.name + ": " + reason);
        }
        return null;
    }

    private static boolean prefixHasOnlyZkmEffects(TransformContext context,
                                                   ClassNode owner,
                                                   MethodNode clinit,
                                                   AbstractInsnNode[] instructions,
                                                   Map<AbstractInsnNode, Integer> indexes,
                                                   int boundaryIndex) {
        for (int index = 0; index < boundaryIndex; index++) {
            AbstractInsnNode insn = instructions[index];
            if (insn instanceof InvokeDynamicInsnNode) {
                return false;
            }
            if (insn instanceof MethodInsnNode call) {
                Optional<SetterTarget> setter = staticSetter(context, owner, call);
                if (setter.isPresent()
                        && context.isZkmArtifactField(setter.get().field.owner,
                        setter.get().field.name, setter.get().field.desc)) {
                    continue;
                }
                if (!isSafeZkmPrefixCall(context, owner, call)) {
                    return false;
                }
            }
            if (insn instanceof FieldInsnNode field) {
                if (field.getOpcode() == PUTSTATIC) {
                    if (!field.owner.equals(owner.name)
                            || !context.isZkmArtifactField(
                            field.owner, field.name, field.desc)) {
                        return false;
                    }
                } else if (field.getOpcode() == PUTFIELD) {
                    return false;
                } else if ((field.getOpcode() == GETSTATIC || field.getOpcode() == GETFIELD)
                        && !isSafeClinitFieldRead(context, owner, field)) {
                    return false;
                }
            }
            if (insn.getOpcode() == MONITORENTER || insn.getOpcode() == MONITOREXIT) {
                return false;
            }
        }
        return true;
    }

    private static boolean isSafeZkmPrefixCall(TransformContext context,
                                               ClassNode owner,
                                               MethodInsnNode call) {
        if (isSafeClinitCall(context, owner, call)) {
            return true;
        }
        return call.getOpcode() == INVOKESPECIAL
                && call.name.equals("<init>")
                && (call.owner.equals("java/lang/RuntimeException")
                || call.owner.equals("java/lang/IllegalStateException")
                || call.owner.equals("java/lang/IllegalArgumentException"));
    }

    private static List<TryCatchBlockNode> suffixTryCatchBlocks(
            MethodNode clinit,
            Map<AbstractInsnNode, Integer> indexes,
            int boundaryIndex) {
        List<TryCatchBlockNode> result = new ArrayList<>();
        if (clinit.tryCatchBlocks == null) {
            return result;
        }
        for (TryCatchBlockNode block : clinit.tryCatchBlocks) {
            int start = indexes.getOrDefault(block.start, -1);
            int end = indexes.getOrDefault(block.end, -1);
            int handler = indexes.getOrDefault(block.handler, -1);
            if (start < 0 || end < 0 || handler < 0) {
                return null;
            }
            boolean suffixStart = start >= boundaryIndex;
            boolean suffixEnd = end >= boundaryIndex;
            boolean suffixHandler = handler >= boundaryIndex;
            if (suffixStart || suffixEnd || suffixHandler) {
                if (!(suffixStart && suffixEnd && suffixHandler)) {
                    return null;
                }
                result.add(block);
            }
        }
        return result;
    }

    private static boolean hasSuffixEdgeToPrefix(MethodNode clinit,
                                                 AbstractInsnNode[] instructions,
                                                 Map<AbstractInsnNode, Integer> indexes,
                                                 int boundaryIndex) {
        for (int index = boundaryIndex; index < instructions.length; index++) {
            AbstractInsnNode insn = instructions[index];
            if (insn instanceof JumpInsnNode jump
                    && indexes.getOrDefault(jump.label, -1) < boundaryIndex) {
                return true;
            }
            if (insn instanceof TableSwitchInsnNode table) {
                if (indexes.getOrDefault(table.dflt, -1) < boundaryIndex) {
                    return true;
                }
                for (LabelNode label : table.labels) {
                    if (indexes.getOrDefault(label, -1) < boundaryIndex) {
                        return true;
                    }
                }
            }
            if (insn instanceof LookupSwitchInsnNode lookup) {
                if (indexes.getOrDefault(lookup.dflt, -1) < boundaryIndex) {
                    return true;
                }
                for (LabelNode label : lookup.labels) {
                    if (indexes.getOrDefault(label, -1) < boundaryIndex) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    private static Map<VarInsnNode, Object> suffixLocalReplacements(
            TransformContext context,
            MethodNode clinit,
            AbstractInsnNode[] instructions,
            Map<AbstractInsnNode, Integer> indexes,
            Frame<SourceValue>[] frames,
            int boundaryIndex) {
        Map<VarInsnNode, Object> replacements = new IdentityHashMap<>();
        for (int index = boundaryIndex; index < instructions.length; index++) {
            AbstractInsnNode insn = instructions[index];
            if (insn instanceof IincInsnNode increment) {
                Frame<SourceValue> frame = frames[index];
                if (frame == null || increment.var >= frame.getLocals()
                        || hasPrefixSource(frame.getLocal(increment.var), indexes, boundaryIndex)) {
                    return null;
                }
                continue;
            }
            if (!(insn instanceof VarInsnNode load) || !isLoadOpcode(load.getOpcode())) {
                continue;
            }
            Frame<SourceValue> frame = frames[index];
            if (frame == null || load.var >= frame.getLocals()) {
                return null;
            }
            SourceValue local = frame.getLocal(load.var);
            if (!hasPrefixSource(local, indexes, boundaryIndex)) {
                continue;
            }
            Type type = loadType(load.getOpcode());
            ValueResolver.Producer producer = ValueResolver.readProducer(
                    context, clinit, load, type, 0);
            if (producer == null || !producer.known()
                    || producer.value() == null
                    || !canInline(producer.value())) {
                return null;
            }
            replacements.put(load, producer.value());
        }
        return replacements;
    }

    private static boolean hasPrefixSource(SourceValue value,
                                           Map<AbstractInsnNode, Integer> indexes,
                                           int boundaryIndex) {
        if (value == null || value.insns.isEmpty()) {
            return true;
        }
        for (AbstractInsnNode source : value.insns) {
            if (indexes.getOrDefault(source, -1) < boundaryIndex) {
                return true;
            }
        }
        return false;
    }

    private static boolean isLoadOpcode(int opcode) {
        return opcode == ILOAD || opcode == LLOAD || opcode == FLOAD
                || opcode == DLOAD || opcode == ALOAD;
    }

    private static Type loadType(int opcode) {
        return switch (opcode) {
            case LLOAD -> Type.LONG_TYPE;
            case FLOAD -> Type.FLOAT_TYPE;
            case DLOAD -> Type.DOUBLE_TYPE;
            case ALOAD -> Type.getType(Object.class);
            default -> Type.INT_TYPE;
        };
    }

    private static int firstExecutableIndex(AbstractInsnNode[] instructions, int start) {
        for (int index = start; index < instructions.length; index++) {
            if (instructions[index].getOpcode() >= 0) {
                return index;
            }
        }
        return -1;
    }

    private static Map<AbstractInsnNode, Integer> instructionIndexes(
            AbstractInsnNode[] instructions) {
        Map<AbstractInsnNode, Integer> indexes = new IdentityHashMap<>();
        for (int index = 0; index < instructions.length; index++) {
            indexes.put(instructions[index], index);
        }
        return indexes;
    }

    private static boolean rebuildPartial(TransformContext context,
                                          ClassNode owner,
                                          MethodNode clinit,
                                          PartialPlan plan) {
        MethodNode backup = copyMethod(clinit);
        while (clinit.instructions.getFirst() != null
                && clinit.instructions.getFirst() != plan.boundary) {
            clinit.instructions.remove(clinit.instructions.getFirst());
        }
        if (clinit.instructions.getFirst() != plan.boundary) {
            restoreMethod(owner, clinit, backup);
            return false;
        }

        InsnList prefix = new InsnList();
        for (Assignment assignment : plan.assignments.values()) {
            addKnownValue(prefix, assignment);
            prefix.add(new FieldInsnNode(PUTSTATIC,
                    assignment.owner, assignment.name, assignment.desc));
        }
        clinit.instructions.insertBefore(plan.boundary, prefix);
        for (Map.Entry<VarInsnNode, Object> replacement : plan.localReplacements.entrySet()) {
            clinit.instructions.insertBefore(
                    replacement.getKey(), AsmHelper.pushConstant(replacement.getValue()));
            clinit.instructions.remove(replacement.getKey());
        }
        clinit.tryCatchBlocks = new ArrayList<>(plan.suffixTryCatch);
        clinit.maxStack = Math.max(clinit.maxStack, 8);
        if (clinit.localVariables != null) {
            clinit.localVariables.clear();
        }
        if (clinit.visibleLocalVariableAnnotations != null) {
            clinit.visibleLocalVariableAnnotations.clear();
        }
        if (clinit.invisibleLocalVariableAnnotations != null) {
            clinit.invisibleLocalVariableAnnotations.clear();
        }
        ValueResolver.invalidateAnalysis(clinit);

        List<BytecodeValidator.Issue> issues = BytecodeValidator.validate(owner);
        if (!issues.isEmpty()) {
            restoreMethod(owner, clinit, backup);
            if (context.options().debug) {
                context.log().debug("partial static pool rebuild rolled back "
                        + owner.name + ": " + issues.get(0).message());
            }
            return false;
        }
        if (context.options().debug) {
            context.log().debug("partially rebuilt ZKM static pools in " + owner.name
                    + " and preserved the business initializer suffix");
        }
        return true;
    }

    private static MethodNode copyMethod(MethodNode method) {
        MethodNode copy = new MethodNode(ASM9, method.access, method.name, method.desc,
                method.signature,
                method.exceptions == null ? null : method.exceptions.toArray(String[]::new));
        method.accept(copy);
        return copy;
    }

    private static void restoreMethod(ClassNode owner, MethodNode current, MethodNode backup) {
        int index = owner.methods.indexOf(current);
        if (index >= 0) {
            owner.methods.set(index, backup);
        }
    }

    private static Map<String, Assignment> reject(TransformContext context,
                                                  ClassNode owner,
                                                  String reason) {
        if (context.options().debug && hasKnownArtifactArray(context, owner)) {
            context.log().debug("static-init-rebuild skipped " + owner.name + ": " + reason);
        }
        return Map.of();
    }

    private static boolean hasKnownArtifactArray(TransformContext context, ClassNode owner) {
        for (org.objectweb.asm.tree.FieldNode field : owner.fields) {
            Optional<Object> known = context.knownValues().getStatic(
                    owner.name, field.name, field.desc);
            if (known.isPresent()
                    && known.get().getClass().isArray()
                    && context.isZkmArtifactField(owner.name, field.name, field.desc)) {
                return true;
            }
        }
        return false;
    }

    private static boolean isSafeClinitCall(TransformContext context,
                                            ClassNode owner,
                                            MethodInsnNode call) {
        if (isPureByteStringHelper(context, owner, call)) {
            return true;
        }
        if (call.owner.equals("java/util/HashMap")
                && call.name.equals("<init>")
                && call.desc.equals("(I)V")) {
            return true;
        }
        if (call.owner.equals("java/lang/Object")) {
            return call.name.equals("<init>");
        }
        if (call.owner.equals("java/lang/String")) {
            return switch (call.name) {
                case "<init>", "length", "substring", "charAt", "toCharArray",
                        "getBytes", "intern", "valueOf", "equals", "hashCode" -> true;
                default -> false;
            };
        }
        if (call.owner.equals("java/lang/StringBuilder")
                || call.owner.equals("java/lang/StringBuffer")) {
            return call.name.equals("<init>")
                    || call.name.equals("append")
                    || call.name.equals("toString")
                    || call.name.equals("length")
                    || call.name.equals("charAt");
        }
        return call.owner.startsWith("javax/crypto/")
                || call.owner.equals("javax/crypto/Cipher")
                || call.owner.equals("javax/crypto/SecretKeyFactory")
                || call.owner.startsWith("java/nio/charset/")
                || call.owner.equals("java/lang/Integer")
                || call.owner.equals("java/lang/Long")
                || call.owner.equals("java/lang/Float")
                || call.owner.equals("java/lang/Double")
                || call.owner.equals("java/lang/Boolean")
                || call.owner.equals("java/lang/Character")
                || call.owner.equals("java/lang/Short")
                || call.owner.equals("java/lang/Byte");
    }

    private static boolean isPureByteStringHelper(TransformContext context,
                                                  ClassNode owner,
                                                  MethodInsnNode call) {
        if (call.getOpcode() != INVOKESTATIC
                || !call.owner.equals(owner.name)
                || !call.desc.equals("([B)Ljava/lang/String;")) {
            return false;
        }
        Optional<MethodNode> target = context.findMethod(call.owner, call.name, call.desc);
        if (target.isEmpty()) {
            return false;
        }
        boolean createsString = false;
        for (AbstractInsnNode insn : target.get().instructions.toArray()) {
            if (insn instanceof FieldInsnNode) {
                return false;
            }
            if (insn instanceof MethodInsnNode nested) {
                if (!nested.owner.equals("java/lang/String")
                        || !nested.name.equals("<init>")) {
                    return false;
                }
                createsString = true;
            }
            if (insn instanceof TypeInsnNode type
                    && type.getOpcode() == NEW
                    && type.desc.equals("java/lang/String")) {
                createsString = true;
            }
        }
        return createsString;
    }

    private static boolean isDirectArrayAllocation(AbstractInsnNode instruction) {
        return instruction != null
                && (instruction.getOpcode() == ANEWARRAY || instruction.getOpcode() == NEWARRAY);
    }

    private static Object assignmentValue(TransformContext context,
                                          ClassNode owner,
                                          FieldInsnNode field,
                                          AbstractInsnNode producerEnd) {
        if (producerEnd != null
                && producerEnd.getOpcode() == ACONST_NULL
                && (field.desc.startsWith("[") || field.desc.startsWith("L"))
                && context.isZkmArtifactField(field.owner, field.name, field.desc)) {
            return NullValue.INSTANCE;
        }
        Optional<Object> known = context.knownValues().getStatic(
                field.owner, field.name, field.desc);
        if (known.isPresent()) {
            Object value = known.get();
            if (canInline(value)) {
                return value;
            }
            EmptyArray empty = emptyKnownArray(field.desc, value);
            if (empty != null) {
                return empty;
            }
        }
        Optional<Object> map = emptyHashMapInitializer(context, owner, field, producerEnd);
        if (map.isPresent()) {
            return map.get();
        }
        return emptyArrayInitializer(context, field, producerEnd).orElse(null);
    }

    private static Optional<Object> emptyHashMapInitializer(TransformContext context,
                                                            ClassNode owner,
                                                            FieldInsnNode put,
                                                            AbstractInsnNode producerEnd) {
        if (!context.isZkmArtifactField(put.owner, put.name, put.desc)
                || !(put.desc.equals("Ljava/util/Map;")
                || put.desc.equals("Ljava/util/HashMap;"))) {
            return Optional.empty();
        }
        AbstractInsnNode initInsn = producerEnd;
        if (!(initInsn instanceof MethodInsnNode init)
                || init.getOpcode() != INVOKESPECIAL
                || !init.owner.equals("java/util/HashMap")
                || !init.name.equals("<init>")
                || !init.desc.equals("(I)V")) {
            return Optional.empty();
        }
        AbstractInsnNode capacityInsn = AsmHelper.previousReal(init);
        Optional<Integer> capacity = AsmHelper.intValue(capacityInsn);
        AbstractInsnNode dupInsn = AsmHelper.previousReal(capacityInsn);
        AbstractInsnNode newInsn = AsmHelper.previousReal(dupInsn);
        if (capacity.isEmpty()
                || capacity.get() < 0
                || dupInsn == null
                || dupInsn.getOpcode() != DUP
                || !(newInsn instanceof TypeInsnNode type)
                || type.getOpcode() != NEW
                || !type.desc.equals("java/util/HashMap")) {
            return Optional.empty();
        }
        return Optional.of(new EmptyHashMap(capacity.get()));
    }

    private static Optional<Object> emptyArrayInitializer(TransformContext context,
                                                          FieldInsnNode field,
                                                          AbstractInsnNode producerEnd) {
        if (!context.isZkmArtifactField(field.owner, field.name, field.desc)
                || !field.desc.startsWith("[")) {
            return Optional.empty();
        }
        if (!(producerEnd instanceof TypeInsnNode referenceArray)
                && !(producerEnd instanceof IntInsnNode primitiveArray)) {
            return Optional.empty();
        }
        if (producerEnd.getOpcode() != ANEWARRAY && producerEnd.getOpcode() != NEWARRAY) {
            return Optional.empty();
        }
        Optional<Integer> length = AsmHelper.intValue(AsmHelper.previousReal(producerEnd));
        if (length.isEmpty() || length.get() < 0) {
            return Optional.empty();
        }
        return Optional.of(new EmptyArray(field.desc, length.get()));
    }

    private static EmptyArray emptyKnownArray(String desc, Object value) {
        if (!desc.startsWith("[") || !value.getClass().isArray()) {
            return null;
        }
        int length = Array.getLength(value);
        for (int index = 0; index < length; index++) {
            Object element = Array.get(value, index);
            if (element != null && (!(element instanceof Number number)
                    || Double.doubleToRawLongBits(number.doubleValue()) != 0L)
                    && (!(element instanceof Boolean bool) || bool)
                    && (!(element instanceof Character character) || character != 0)) {
                return null;
            }
        }
        return new EmptyArray(desc, length);
    }

    private static Optional<SetterTarget> staticSetter(TransformContext context,
                                                       ClassNode owner,
                                                       MethodInsnNode call) {
        if (call.getOpcode() != INVOKESTATIC || !call.owner.equals(owner.name)) {
            return Optional.empty();
        }
        Type[] args = Type.getArgumentTypes(call.desc);
        if (args.length != 1 || Type.getReturnType(call.desc).getSort() != Type.VOID) {
            return Optional.empty();
        }
        Optional<MethodNode> target = context.findMethod(call.owner, call.name, call.desc);
        if (target.isEmpty()) {
            return Optional.empty();
        }
        java.util.List<AbstractInsnNode> insns = AsmHelper.realInstructions(target.get());
        if (insns.size() != 3
                || !(insns.get(0) instanceof VarInsnNode load)
                || load.var != 0
                || load.getOpcode() != loadOpcode(args[0])
                || !(insns.get(1) instanceof FieldInsnNode field)
                || field.getOpcode() != PUTSTATIC
                || !field.owner.equals(owner.name)
                || !field.desc.equals(args[0].getDescriptor())
                || insns.get(2).getOpcode() != RETURN
                || context.isFieldExcluded(field.owner, field.name, field.desc)) {
            return Optional.empty();
        }
        return Optional.of(new SetterTarget(field));
    }

    private static Optional<AbstractInsnNode> setterArgumentProducer(ClassNode owner,
                                                                    MethodNode method,
                                                                    MethodInsnNode call) {
        AbstractInsnNode[] instructions = method.instructions.toArray();
        int callIndex = -1;
        for (int index = 0; index < instructions.length; index++) {
            if (instructions[index] == call) {
                callIndex = index;
                break;
            }
        }
        if (callIndex < 0) {
            return Optional.empty();
        }
        try {
            Frame<SourceValue>[] frames = new Analyzer<>(
                    new SourceInterpreter()).analyze(owner.name, method);
            Frame<SourceValue> frame = frames[callIndex];
            if (frame == null || frame.getStackSize() < 1) {
                return Optional.empty();
            }
            SourceValue source = frame.getStack(frame.getStackSize() - 1);
            if (source == null || source.insns.size() != 1) {
                return Optional.empty();
            }
            return Optional.of(source.insns.iterator().next());
        } catch (AnalyzerException | RuntimeException ignored) {
            return Optional.empty();
        }
    }

    private static int loadOpcode(Type type) {
        return switch (type.getSort()) {
            case Type.LONG -> LLOAD;
            case Type.FLOAT -> FLOAD;
            case Type.DOUBLE -> DLOAD;
            case Type.ARRAY, Type.OBJECT -> ALOAD;
            default -> ILOAD;
        };
    }

    private static boolean isSafeClinitFieldRead(TransformContext context,
                                                 ClassNode owner,
                                                 FieldInsnNode field) {
        if (field.getOpcode() != GETSTATIC) {
            return false;
        }
        if (field.owner.equals(owner.name)
                && context.knownValues().getStatic(field.owner, field.name, field.desc).isPresent()) {
            return true;
        }
        if (!field.desc.equals("Ljava/lang/Class;")) {
            return false;
        }
        return field.owner.startsWith("java/lang/");
    }

    private static void rebuild(MethodNode clinit, Map<String, Assignment> assignments) {
        while (clinit.instructions.getFirst() != null) {
            clinit.instructions.remove(clinit.instructions.getFirst());
        }

        InsnList replacement = new InsnList();
        for (Assignment assignment : assignments.values()) {
            addKnownValue(replacement, assignment);
            replacement.add(new FieldInsnNode(PUTSTATIC, assignment.owner, assignment.name, assignment.desc));
        }
        replacement.add(new InsnNode(RETURN));
        clinit.instructions.add(replacement);
        clinit.maxStack = Math.max(clinit.maxStack, 6);
        clinit.tryCatchBlocks.clear();
        if (clinit.localVariables != null) {
            clinit.localVariables.clear();
        }
    }

    private static boolean isAlreadyRebuilt(MethodNode clinit, Map<String, Assignment> assignments) {
        if (assignments.values().stream().anyMatch(assignment -> assignment.desc.startsWith("["))) {
            return isStraightLineArrayInitializer(clinit, assignments);
        }
        java.util.List<AbstractInsnNode> insns = AsmHelper.realInstructions(clinit);
        if (insns.size() != assignments.size() * 2 + 1 || insns.get(insns.size() - 1).getOpcode() != RETURN) {
            return false;
        }

        int index = 0;
        for (Assignment assignment : assignments.values()) {
            Optional<Object> constant = AsmHelper.constantValue(insns.get(index++));
            if (constant.isEmpty() || !normalized(constant.get()).equals(normalized(assignment.value))) {
                return false;
            }
            AbstractInsnNode putInsn = insns.get(index++);
            if (!(putInsn instanceof FieldInsnNode put)
                    || put.getOpcode() != PUTSTATIC
                    || !put.owner.equals(assignment.owner)
                    || !put.name.equals(assignment.name)
                    || !put.desc.equals(assignment.desc)) {
                return false;
            }
        }
        return true;
    }

    private static boolean isStraightLineArrayInitializer(MethodNode clinit,
                                                          Map<String, Assignment> assignments) {
        if (clinit.tryCatchBlocks != null && !clinit.tryCatchBlocks.isEmpty()) {
            return false;
        }
        Set<String> seen = new HashSet<>();
        java.util.List<AbstractInsnNode> insns = AsmHelper.realInstructions(clinit);
        if (insns.isEmpty() || insns.get(insns.size() - 1).getOpcode() != RETURN) {
            return false;
        }
        for (AbstractInsnNode insn : insns) {
            if (insn instanceof JumpInsnNode
                    || insn instanceof org.objectweb.asm.tree.TableSwitchInsnNode
                    || insn instanceof org.objectweb.asm.tree.LookupSwitchInsnNode
                    || insn instanceof InvokeDynamicInsnNode) {
                return false;
            }
            if (insn instanceof MethodInsnNode call
                    && !(call.getOpcode() == INVOKESPECIAL
                    && call.owner.equals("java/util/HashMap")
                    && call.name.equals("<init>")
                    && call.desc.equals("(I)V"))) {
                return false;
            }
            if (insn instanceof FieldInsnNode field) {
                if (field.getOpcode() != PUTSTATIC
                        || !assignments.containsKey(field.name + ":" + field.desc)
                        || !seen.add(field.name + ":" + field.desc)) {
                    return false;
                }
            }
        }
        return seen.size() == assignments.size();
    }

    private static void addKnownValue(InsnList instructions, Assignment assignment) {
        Object value = assignment.value;
        if (value == NullValue.INSTANCE) {
            instructions.add(new InsnNode(ACONST_NULL));
            return;
        }
        if (value instanceof EmptyHashMap map) {
            instructions.add(new TypeInsnNode(NEW, "java/util/HashMap"));
            instructions.add(new InsnNode(DUP));
            instructions.add(AsmHelper.pushConstant(map.capacity));
            instructions.add(new MethodInsnNode(
                    INVOKESPECIAL, "java/util/HashMap", "<init>", "(I)V", false));
            return;
        }
        if (value instanceof EmptyArray array) {
            addEmptyArray(instructions, array.desc, array.length);
            return;
        }
        if (!value.getClass().isArray()) {
            instructions.add(AsmHelper.pushConstant(value));
            return;
        }

        int length = Array.getLength(value);
        instructions.add(AsmHelper.pushConstant(length));
        int storeOpcode;
        if (assignment.desc.equals("[Ljava/lang/String;")) {
            instructions.add(new TypeInsnNode(ANEWARRAY, "java/lang/String"));
            storeOpcode = AASTORE;
        } else {
            int arrayType = primitiveArrayType(assignment.desc);
            if (arrayType < 0) {
                throw new IllegalArgumentException("Unsupported static array descriptor: " + assignment.desc);
            }
            instructions.add(new IntInsnNode(NEWARRAY, arrayType));
            storeOpcode = primitiveArrayStoreOpcode(assignment.desc);
        }

        for (int index = 0; index < length; index++) {
            Object element = Array.get(value, index);
            instructions.add(new InsnNode(DUP));
            instructions.add(AsmHelper.pushConstant(index));
            if (element == null) {
                instructions.add(new InsnNode(ACONST_NULL));
            } else {
                instructions.add(AsmHelper.pushConstant(element));
            }
            instructions.add(new InsnNode(storeOpcode));
        }
    }

    private static int primitiveArrayType(String desc) {
        return switch (desc) {
            case "[Z" -> T_BOOLEAN;
            case "[B" -> T_BYTE;
            case "[C" -> T_CHAR;
            case "[S" -> T_SHORT;
            case "[I" -> T_INT;
            case "[J" -> T_LONG;
            case "[F" -> T_FLOAT;
            case "[D" -> T_DOUBLE;
            default -> -1;
        };
    }

    private static void addEmptyArray(InsnList instructions, String desc, int length) {
        instructions.add(AsmHelper.pushConstant(length));
        if (desc.startsWith("[L")) {
            instructions.add(new TypeInsnNode(
                    ANEWARRAY, desc.substring(2, desc.length() - 1)));
        } else if (desc.startsWith("[[")) {
            instructions.add(new TypeInsnNode(ANEWARRAY, desc.substring(1)));
        } else {
            int arrayType = primitiveArrayType(desc);
            if (arrayType < 0) {
                throw new IllegalArgumentException("Unsupported static array descriptor: " + desc);
            }
            instructions.add(new IntInsnNode(NEWARRAY, arrayType));
        }
    }

    private static int primitiveArrayStoreOpcode(String desc) {
        return switch (desc) {
            case "[Z", "[B" -> BASTORE;
            case "[C" -> CASTORE;
            case "[S" -> SASTORE;
            case "[I" -> IASTORE;
            case "[J" -> LASTORE;
            case "[F" -> FASTORE;
            case "[D" -> DASTORE;
            default -> throw new IllegalArgumentException("Unsupported static array descriptor: " + desc);
        };
    }

    private static Object normalized(Object value) {
        if (value instanceof Boolean bool) {
            return bool ? 1 : 0;
        }
        if (value instanceof Character c) {
            return (int) c;
        }
        if (value instanceof Byte || value instanceof Short) {
            return ((Number) value).intValue();
        }
        return value;
    }

    private static boolean canInline(Object value) {
        return value instanceof String
                || value instanceof Integer
                || value instanceof Long
                || value instanceof Float
                || value instanceof Double
                || value instanceof Boolean
                || value instanceof Byte
                || value instanceof Short
                || value instanceof Character
                || value instanceof EmptyHashMap
                || value instanceof EmptyArray
                || value == NullValue.INSTANCE
                || value instanceof String[]
                || value instanceof boolean[]
                || value instanceof byte[]
                || value instanceof char[]
                || value instanceof short[]
                || value instanceof int[]
                || value instanceof long[]
                || value instanceof float[]
                || value instanceof double[];
    }

    private static MethodNode findClinit(JarClass jarClass) {
        for (MethodNode method : jarClass.node().methods) {
            if (method.name.equals("<clinit>") && method.desc.equals("()V")) {
                return method;
            }
        }
        return null;
    }

    private record Assignment(String owner, String name, String desc, Object value) {
    }

    private record PartialPlan(
            Map<String, Assignment> assignments,
            AbstractInsnNode boundary,
            Map<VarInsnNode, Object> localReplacements,
            List<TryCatchBlockNode> suffixTryCatch) {
    }

    private record EmptyHashMap(int capacity) {
    }

    private record EmptyArray(String desc, int length) {
    }

    private record SetterTarget(FieldInsnNode field) {
    }

    private enum NullValue {
        INSTANCE
    }
}
