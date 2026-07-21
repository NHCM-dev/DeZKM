package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.IntInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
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
import org.objectweb.asm.tree.analysis.BasicInterpreter;
import org.objectweb.asm.tree.analysis.BasicValue;
import org.objectweb.asm.tree.analysis.Frame;
import org.objectweb.asm.tree.analysis.SourceInterpreter;
import org.objectweb.asm.tree.analysis.SourceValue;

import java.util.List;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.Optional;
import java.util.Set;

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
            ClassNode owner = jarClass.node();
            boolean enumClass = (owner.access & ACC_ENUM) != 0;
            MethodNode clinit = findClinit(jarClass);
            if (clinit == null || context.isMethodExcluded(owner, clinit)) {
                continue;
            }
            int clinitIndex = owner.methods.indexOf(clinit);
            MethodNode backup = copyMethod(clinit);
            if (!enumClass && removeEntireDeadInitializer(owner, clinit)) {
                if (validateOrRestore(context, owner, clinit, backup, clinitIndex)) {
                    changes++;
                }
                continue;
            }
            AbstractInsnNode tailStart = enumClass ? findEnumInitializerStart(owner, clinit) : null;
            if (tailStart == null) {
                tailStart = findTailStart(owner.name, clinit);
            }
            AbstractInsnNode tailBoundary = metadataBoundary(tailStart);
            InsnList preservedSetters = collectPreservedSetters(
                    owner, clinit.instructions.getFirst(), tailBoundary);
            boolean distinctTail = tailStart != null && tailBoundary != clinit.instructions.getFirst();
            boolean stackSafe = tailStart != null
                    && (isClassForNameStart(tailStart)
                    || hasEmptyStackAt(owner.name, clinit, tailStart)
                    || isLegacyArrayEntry(clinit, tailBoundary, tailStart));
            boolean prefixSafe = distinctTail && safeDeadPrefix(owner, clinit, tailBoundary);
            if (!distinctTail || preservedSetters == null || !stackSafe || !prefixSafe) {
                if (context.options().debug
                        && tailStart != null
                        && containsMethod(clinit, "java/lang/String", "toCharArray")) {
                    context.log().debug("static-tail skipped " + owner.name
                            + " [distinct=" + distinctTail
                            + ", setters=" + (preservedSetters != null)
                            + ", emptyStack=" + stackSafe
                            + ", deadPrefix=" + prefixSafe
                            + ", tailOpcode=" + tailStart.getOpcode()
                            + ", tailIndex=" + clinit.instructions.indexOf(tailStart)
                            + ", boundaryIndex=" + clinit.instructions.indexOf(tailBoundary)
                            + "]");
                }
                if (enumClass) {
                    continue;
                }
                AbstractInsnNode suffixStart = findDeadSuffixStart(owner, clinit);
                if (suffixStart == null || !hasEmptyStackAt(owner.name, clinit, suffixStart)) {
                    continue;
                }
                removeFromToReturn(clinit, suffixStart);
                clearDebugState(clinit);
                if (validateOrRestore(context, owner, clinit, backup, clinitIndex)) {
                    changes++;
                }
                continue;
            }
            removeBefore(clinit.instructions, tailBoundary);
            if (preservedSetters.size() > 0) {
                clinit.instructions.insertBefore(tailBoundary, preservedSetters);
            }
            if (!enumClass) {
                AbstractInsnNode suffixStart = findDeadSuffixStart(owner, clinit);
                if (suffixStart != null && hasEmptyStackAt(owner.name, clinit, suffixStart)) {
                    removeFromToReturn(clinit, suffixStart);
                }
            }
            clearDebugState(clinit);
            if (validateOrRestore(context, owner, clinit, backup, clinitIndex)) {
                changes++;
            }
        }
        return changes;
    }

    private static MethodNode copyMethod(MethodNode method) {
        MethodNode copy = new MethodNode(ASM9, method.access, method.name, method.desc,
                method.signature, method.exceptions == null ? null : method.exceptions.toArray(String[]::new));
        method.accept(copy);
        return copy;
    }

    private static boolean validateOrRestore(TransformContext context,
                                             ClassNode owner,
                                             MethodNode transformed,
                                             MethodNode backup,
                                             int originalIndex) {
        List<BytecodeValidator.Issue> issues = BytecodeValidator.validate(owner);
        if (issues.isEmpty()) {
            return true;
        }
        int currentIndex = owner.methods.indexOf(transformed);
        if (currentIndex >= 0) {
            owner.methods.set(currentIndex, backup);
        } else {
            owner.methods.add(Math.min(originalIndex, owner.methods.size()), backup);
        }
        if (context.options().debug) {
            context.log().debug("static-tail prune rolled back " + owner.name + ": "
                    + issues.get(0).message());
        }
        return false;
    }

    private static AbstractInsnNode metadataBoundary(AbstractInsnNode instruction) {
        if (instruction == null) {
            return null;
        }
        AbstractInsnNode boundary = instruction;
        while (boundary.getPrevious() != null && boundary.getPrevious().getOpcode() < 0) {
            boundary = boundary.getPrevious();
        }
        return boundary;
    }

    private static boolean isClassForNameStart(AbstractInsnNode start) {
        return start instanceof LdcInsnNode ldc
                && ldc.cst instanceof String
                && AsmHelper.nextReal(start) instanceof MethodInsnNode call
                && call.getOpcode() == INVOKESTATIC
                && call.owner.equals("java/lang/Class")
                && call.name.equals("forName")
                && call.desc.equals("(Ljava/lang/String;)Ljava/lang/Class;");
    }

    private static boolean containsMethod(MethodNode method, String owner, String name) {
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof MethodInsnNode call
                    && call.owner.equals(owner)
                    && call.name.equals(name)) {
                return true;
            }
        }
        return false;
    }

    private static boolean isLegacyArrayEntry(MethodNode method,
                                              AbstractInsnNode boundary,
                                              AbstractInsnNode start) {
        AbstractInsnNode array = AsmHelper.nextReal(start);
        if (!AsmHelper.intValue(start).isPresent()
                || !(array instanceof TypeInsnNode || array instanceof IntInsnNode)
                || (array.getOpcode() != ANEWARRAY && array.getOpcode() != NEWARRAY)) {
            return false;
        }
        AbstractInsnNode physicalPredecessor = AsmHelper.previousReal(boundary);
        if (physicalPredecessor == null
                || (physicalPredecessor.getOpcode() != RET
                && physicalPredecessor.getOpcode() != GOTO
                && !(physicalPredecessor instanceof TableSwitchInsnNode)
                && !(physicalPredecessor instanceof LookupSwitchInsnNode)
                && physicalPredecessor.getOpcode() != RETURN
                && physicalPredecessor.getOpcode() != ATHROW)) {
            return false;
        }

        Set<LabelNode> entryLabels = Collections.newSetFromMap(new IdentityHashMap<>());
        for (AbstractInsnNode cursor = boundary; cursor != null && cursor != start; cursor = cursor.getNext()) {
            if (cursor instanceof LabelNode label) {
                entryLabels.add(label);
            } else if (cursor.getOpcode() >= 0) {
                return false;
            }
        }
        if (start instanceof LabelNode label) {
            entryLabels.add(label);
        }
        if (entryLabels.isEmpty()) {
            return false;
        }
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (!(insn instanceof JumpInsnNode jump)
                    || jump.getOpcode() != GOTO
                    || !entryLabels.contains(jump.label)) {
                continue;
            }
            AbstractInsnNode beforeJump = AsmHelper.previousReal(jump);
            return beforeJump != null
                    && (beforeJump.getOpcode() == POP || beforeJump.getOpcode() == POP2);
        }
        return false;
    }

    private static boolean hasEmptyStackAt(String owner, MethodNode method, AbstractInsnNode target) {
        AbstractInsnNode[] instructions = method.instructions.toArray();
        int index = -1;
        for (int i = 0; i < instructions.length; i++) {
            if (instructions[i] == target) {
                index = i;
                break;
            }
        }
        if (index < 0) {
            return false;
        }
        try {
            Frame<SourceValue>[] frames = new Analyzer<>(new SourceInterpreter()).analyze(owner, method);
            Frame<SourceValue> frame = frames[index];
            return frame != null && frame.getStackSize() == 0;
        } catch (AnalyzerException | RuntimeException ignored) {
            try {
                Frame<BasicValue>[] frames = new Analyzer<>(new BasicInterpreter()).analyze(owner, method);
                Frame<BasicValue> frame = frames[index];
                return frame != null && frame.getStackSize() == 0;
            } catch (AnalyzerException | RuntimeException ignoredAgain) {
                return false;
            }
        }
    }

    private static boolean removeEntireDeadInitializer(ClassNode owner, MethodNode clinit) {
        AbstractInsnNode end = firstReturn(clinit);
        if (end == null || !safeDeadSegment(owner, clinit, clinit.instructions.getFirst(), end, false)) {
            return false;
        }
        owner.methods.remove(clinit);
        return true;
    }

    private static AbstractInsnNode findTailStart(String owner, MethodNode clinit) {
        for (AbstractInsnNode insn : clinit.instructions.toArray()) {
            if (insn instanceof LdcInsnNode ldc
                    && ldc.cst instanceof String
                    && AsmHelper.nextReal(insn) instanceof MethodInsnNode call
                    && call.getOpcode() == INVOKESTATIC
                    && call.owner.equals("java/lang/Class")
                    && call.name.equals("forName")
                    && call.desc.equals("(Ljava/lang/String;)Ljava/lang/Class;")
                    && suffixLooksUseful(insn, owner)) {
                return insn;
            }
        }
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

    private static AbstractInsnNode findEnumInitializerStart(ClassNode owner, MethodNode clinit) {
        for (AbstractInsnNode insn : clinit.instructions.toArray()) {
            if (!(insn instanceof TypeInsnNode create)
                    || create.getOpcode() != NEW
                    || !create.desc.equals(owner.name)) {
                continue;
            }
            AbstractInsnNode cursor = AsmHelper.nextReal(create);
            int scanned = 0;
            while (cursor != null && scanned++ < 64) {
                if (cursor instanceof MethodInsnNode init
                        && init.getOpcode() == INVOKESPECIAL
                        && init.owner.equals(owner.name)
                        && init.name.equals("<init>")) {
                    AbstractInsnNode next = AsmHelper.nextReal(init);
                    if (next instanceof FieldInsnNode put
                            && put.getOpcode() == PUTSTATIC
                            && put.owner.equals(owner.name)
                            && put.desc.equals("L" + owner.name + ";")
                            && isEnumConstantField(owner, put.name, put.desc)) {
                        return create;
                    }
                    break;
                }
                int opcode = cursor.getOpcode();
                if (cursor instanceof JumpInsnNode
                        || cursor instanceof TableSwitchInsnNode
                        || cursor instanceof LookupSwitchInsnNode
                        || opcode == PUTSTATIC || opcode == PUTFIELD
                        || opcode == RETURN || opcode == ATHROW) {
                    break;
                }
                cursor = AsmHelper.nextReal(cursor);
            }
        }
        return null;
    }

    private static boolean isEnumConstantField(ClassNode owner, String name, String desc) {
        for (FieldNode field : owner.fields) {
            if (field.name.equals(name)
                    && field.desc.equals(desc)
                    && (field.access & ACC_STATIC) != 0
                    && (field.access & ACC_FINAL) != 0) {
                return true;
            }
        }
        return false;
    }

    private static AbstractInsnNode producerStartForPut(FieldInsnNode put) {
        AbstractInsnNode prev = AsmHelper.previousReal(put);
        if (prev instanceof FieldInsnNode get
                && get.getOpcode() == GETSTATIC
                && get.desc.equals(put.desc)) {
            return prev;
        }
        if (put.desc.startsWith("[")) {
            AbstractInsnNode arrayStart = findDirectArrayInitializerStart(put, put.desc);
            if (arrayStart != null) {
                return includeLeadingConstantLocal(arrayStart);
            }
            arrayStart = findLoopArrayInitializerStart(put, put.desc);
            if (arrayStart != null) {
                return includeLeadingConstantLocal(arrayStart);
            }
        }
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
                && call.owner.equals("java/util/Arrays")
                && call.name.equals("asList")
                && call.desc.equals("([Ljava/lang/Object;)Ljava/util/List;")) {
            AbstractInsnNode arrayStart = findDirectArrayInitializerStart(call, null);
            if (arrayStart != null) {
                return arrayStart;
            }
        }
        if (prev instanceof MethodInsnNode call
                && call.getOpcode() == INVOKESTATIC
                && org.objectweb.asm.Type.getReturnType(call.desc).getDescriptor().equals(put.desc)) {
            AbstractInsnNode arguments = directCallArgumentsStart(call);
            if (arguments != null) {
                return arguments;
            }
        }
        if (prev instanceof MethodInsnNode call
                && org.objectweb.asm.Type.getReturnType(call.desc).getDescriptor().equals(put.desc)) {
            AbstractInsnNode construction = findFluentConstructionStart(call);
            if (construction != null) {
                return construction;
            }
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
            while (cursor != null && scanned++ < 4_096) {
                if (cursor instanceof TypeInsnNode type
                        && type.getOpcode() == NEW
                        && type.desc.equals(init.owner)) {
                    return cursor;
                }
                int opcode = cursor.getOpcode();
                if (opcode == PUTSTATIC || opcode == PUTFIELD || opcode == RETURN || opcode == ATHROW) {
                    break;
                }
                cursor = AsmHelper.previousReal(cursor);
            }
        }
        Optional<Object> constant = AsmHelper.constantValue(prev);
        return constant.isPresent() ? prev : null;
    }

    private static AbstractInsnNode directCallArgumentsStart(MethodInsnNode call) {
        org.objectweb.asm.Type[] arguments = org.objectweb.asm.Type.getArgumentTypes(call.desc);
        if (arguments.length == 0) {
            return call;
        }
        AbstractInsnNode cursor = AsmHelper.previousReal(call);
        AbstractInsnNode start = null;
        for (int i = arguments.length - 1; i >= 0; i--) {
            if (!isDirectCallConstant(cursor, arguments[i])) {
                return null;
            }
            start = cursor;
            cursor = AsmHelper.previousReal(cursor);
        }
        return start;
    }

    private static boolean isDirectCallConstant(AbstractInsnNode insn, org.objectweb.asm.Type type) {
        return switch (type.getSort()) {
            case org.objectweb.asm.Type.BOOLEAN, org.objectweb.asm.Type.BYTE, org.objectweb.asm.Type.CHAR,
                    org.objectweb.asm.Type.SHORT, org.objectweb.asm.Type.INT -> AsmHelper.intValue(insn).isPresent();
            case org.objectweb.asm.Type.LONG -> AsmHelper.longValue(insn).isPresent();
            case org.objectweb.asm.Type.FLOAT -> AsmHelper.floatValue(insn).isPresent();
            case org.objectweb.asm.Type.DOUBLE -> AsmHelper.doubleValue(insn).isPresent();
            case org.objectweb.asm.Type.OBJECT -> insn.getOpcode() == ACONST_NULL
                    || insn instanceof LdcInsnNode ldc
                    && (ldc.cst instanceof String || ldc.cst instanceof org.objectweb.asm.Type);
            default -> false;
        };
    }

    private static AbstractInsnNode findFluentConstructionStart(MethodInsnNode end) {
        AbstractInsnNode cursor = AsmHelper.previousReal(end);
        int scanned = 0;
        while (cursor != null && scanned++ < 128) {
            if (cursor instanceof TypeInsnNode type && type.getOpcode() == NEW) {
                return cursor;
            }
            int opcode = cursor.getOpcode();
            if (opcode == ALOAD || opcode == GETSTATIC || opcode == GETFIELD
                    || opcode == PUTSTATIC || opcode == PUTFIELD
                    || cursor instanceof JumpInsnNode
                    || cursor instanceof TableSwitchInsnNode
                    || cursor instanceof LookupSwitchInsnNode
                    || opcode == RETURN || opcode == ATHROW) {
                return null;
            }
            cursor = AsmHelper.previousReal(cursor);
        }
        return null;
    }

    private static AbstractInsnNode findLoopArrayInitializerStart(AbstractInsnNode end, String arrayDesc) {
        AbstractInsnNode cursor = AsmHelper.previousReal(end);
        int scanned = 0;
        while (cursor != null && scanned++ < 4_096) {
            int opcode = cursor.getOpcode();
            if (cursor instanceof TypeInsnNode array
                    && opcode == ANEWARRAY
                    && objectArrayMatches(arrayDesc, array.desc)) {
                return arraySizeProducerStart(array);
            }
            if (cursor instanceof IntInsnNode array
                    && opcode == NEWARRAY
                    && primitiveArrayMatches(arrayDesc, array.operand)) {
                return arraySizeProducerStart(array);
            }
            if (opcode == PUTSTATIC || opcode == PUTFIELD || opcode == RETURN) {
                return null;
            }
            cursor = AsmHelper.previousReal(cursor);
        }
        return null;
    }

    private static AbstractInsnNode arraySizeProducerStart(AbstractInsnNode array) {
        AbstractInsnNode size = AsmHelper.previousReal(array);
        if (AsmHelper.intValue(size).isPresent()) {
            return size;
        }
        if (!(size instanceof MethodInsnNode call)
                || call.getOpcode() != INVOKEVIRTUAL
                || !call.owner.equals("java/lang/String")
                || !call.name.equals("length")
                || !call.desc.equals("()I")) {
            return null;
        }
        AbstractInsnNode receiver = AsmHelper.previousReal(call);
        if (receiver instanceof LdcInsnNode ldc && ldc.cst instanceof String) {
            return receiver;
        }
        if (!(receiver instanceof VarInsnNode load) || load.getOpcode() != ALOAD) {
            return null;
        }
        AbstractInsnNode cursor = AsmHelper.previousReal(load);
        int scanned = 0;
        while (cursor != null && scanned++ < 64) {
            if (cursor instanceof VarInsnNode store
                    && store.getOpcode() == ASTORE
                    && store.var == load.var) {
                AbstractInsnNode value = AsmHelper.previousReal(store);
                return value instanceof LdcInsnNode ldc && ldc.cst instanceof String ? value : null;
            }
            if (cursor instanceof JumpInsnNode || cursor.getOpcode() == PUTSTATIC || cursor.getOpcode() == RETURN) {
                return null;
            }
            cursor = AsmHelper.previousReal(cursor);
        }
        return null;
    }

    private static AbstractInsnNode includeLeadingConstantLocal(AbstractInsnNode start) {
        AbstractInsnNode storeInsn = AsmHelper.previousReal(start);
        if (!(storeInsn instanceof VarInsnNode store)
                || (store.getOpcode() != ASTORE && store.getOpcode() != ISTORE
                && store.getOpcode() != LSTORE && store.getOpcode() != FSTORE
                && store.getOpcode() != DSTORE)) {
            return start;
        }
        AbstractInsnNode value = AsmHelper.previousReal(store);
        return AsmHelper.constantValue(value).isPresent() ? value : start;
    }

    private static AbstractInsnNode findDirectArrayInitializerStart(AbstractInsnNode end, String arrayDesc) {
        AbstractInsnNode cursor = AsmHelper.previousReal(end);
        int scanned = 0;
        while (cursor != null && scanned++ < 1_024) {
            int opcode = cursor.getOpcode();
            if (cursor instanceof TypeInsnNode array && opcode == ANEWARRAY
                    && objectArrayMatches(arrayDesc, array.desc)) {
                AbstractInsnNode size = AsmHelper.previousReal(array);
                return AsmHelper.intValue(size).isPresent() ? size : null;
            }
            if (cursor instanceof IntInsnNode array && opcode == NEWARRAY
                    && primitiveArrayMatches(arrayDesc, array.operand)) {
                AbstractInsnNode size = AsmHelper.previousReal(array);
                return AsmHelper.intValue(size).isPresent() ? size : null;
            }
            if (cursor instanceof JumpInsnNode
                    || cursor instanceof TableSwitchInsnNode
                    || cursor instanceof LookupSwitchInsnNode
                    || opcode == PUTSTATIC || opcode == PUTFIELD || opcode == INVOKEDYNAMIC
                    || opcode == ATHROW || opcode == RETURN) {
                return null;
            }
            if (cursor instanceof MethodInsnNode) {
                return null;
            }
            cursor = AsmHelper.previousReal(cursor);
        }
        return null;
    }

    private static boolean objectArrayMatches(String arrayDesc, String element) {
        if (arrayDesc == null) {
            return true;
        }
        org.objectweb.asm.Type type = org.objectweb.asm.Type.getType(arrayDesc);
        return type.getSort() == org.objectweb.asm.Type.ARRAY
                && type.getDimensions() == 1
                && type.getElementType().getSort() == org.objectweb.asm.Type.OBJECT
                && type.getElementType().getInternalName().equals(element);
    }

    private static boolean primitiveArrayMatches(String arrayDesc, int operand) {
        if (arrayDesc == null) {
            return true;
        }
        return switch (arrayDesc) {
            case "[Z" -> operand == T_BOOLEAN;
            case "[B" -> operand == T_BYTE;
            case "[C" -> operand == T_CHAR;
            case "[S" -> operand == T_SHORT;
            case "[I" -> operand == T_INT;
            case "[F" -> operand == T_FLOAT;
            case "[J" -> operand == T_LONG;
            case "[D" -> operand == T_DOUBLE;
            default -> false;
        };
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
        return safeDeadSegment(owner, clinit, clinit.instructions.getFirst(), tailStart, true);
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
        if (candidate == null || candidate == end || !safeDeadSegment(owner, clinit, candidate, end, false)) {
            return null;
        }
        return candidate;
    }

    private static boolean safeDeadSegment(ClassNode owner,
                                           MethodNode method,
                                           AbstractInsnNode start,
                                           AbstractInsnNode endExclusive,
                                           boolean allowPreservedSetters) {
        if (hasIncomingEdgeFromOutside(method, start, endExclusive)
                || hasCrossingExceptionRegion(method, start, endExclusive)) {
            return false;
        }
        boolean sawZkmPoolWork = false;
        boolean sawStringTransform = false;
        for (AbstractInsnNode cursor = start; cursor != null && cursor != endExclusive; cursor = cursor.getNext()) {
            int opcode = cursor.getOpcode();
            if (opcode == PUTSTATIC || opcode == PUTFIELD || opcode == INVOKEDYNAMIC || opcode == ATHROW
                    || opcode == MONITORENTER || opcode == MONITOREXIT) {
                return false;
            }
            if (cursor instanceof MethodInsnNode call
                    && !isSafePrefixCall(call)
                    && !(allowPreservedSetters && setterValueBefore(owner, call) != null)) {
                return false;
            }
            if (cursor instanceof MethodInsnNode call
                    && call.owner.equals("java/lang/String")
                    && (call.name.equals("substring")
                    || call.name.equals("toCharArray")
                    || call.name.equals("getBytes")
                    || call.name.equals("intern"))) {
                sawStringTransform = true;
            }
            if (opcode == ANEWARRAY || opcode == NEWARRAY || opcode == AASTORE || opcode == LASTORE || opcode == IASTORE) {
                sawZkmPoolWork = true;
            }
        }
        return sawZkmPoolWork && (!allowPreservedSetters || sawStringTransform);
    }

    private static boolean hasIncomingEdgeFromOutside(MethodNode method,
                                                      AbstractInsnNode start,
                                                      AbstractInsnNode endExclusive) {
        Set<AbstractInsnNode> segment = Collections.newSetFromMap(new IdentityHashMap<>());
        Set<LabelNode> labels = Collections.newSetFromMap(new IdentityHashMap<>());
        for (AbstractInsnNode cursor = start; cursor != null && cursor != endExclusive; cursor = cursor.getNext()) {
            segment.add(cursor);
            if (cursor instanceof LabelNode label) {
                labels.add(label);
            }
        }
        if (labels.isEmpty()) {
            return false;
        }
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (segment.contains(insn)) {
                continue;
            }
            if (insn instanceof JumpInsnNode jump && labels.contains(jump.label)) {
                return true;
            }
            if (insn instanceof TableSwitchInsnNode table) {
                if (labels.contains(table.dflt) || table.labels.stream().anyMatch(labels::contains)) {
                    return true;
                }
            }
            if (insn instanceof LookupSwitchInsnNode lookup) {
                if (labels.contains(lookup.dflt) || lookup.labels.stream().anyMatch(labels::contains)) {
                    return true;
                }
            }
        }
        return false;
    }

    private static boolean hasCrossingExceptionRegion(MethodNode method,
                                                      AbstractInsnNode start,
                                                      AbstractInsnNode endExclusive) {
        if (method.tryCatchBlocks == null || method.tryCatchBlocks.isEmpty()) {
            return false;
        }
        Set<AbstractInsnNode> segment = Collections.newSetFromMap(new IdentityHashMap<>());
        for (AbstractInsnNode cursor = start; cursor != null && cursor != endExclusive; cursor = cursor.getNext()) {
            segment.add(cursor);
        }
        for (TryCatchBlockNode block : method.tryCatchBlocks) {
            int inside = (segment.contains(block.start) ? 1 : 0)
                    + (segment.contains(block.end) ? 1 : 0)
                    + (segment.contains(block.handler) ? 1 : 0);
            if (inside != 0 && inside != 3) {
                return true;
            }
        }
        return false;
    }

    private static boolean isSideEffectBoundary(ClassNode owner, AbstractInsnNode insn) {
        int opcode = insn.getOpcode();
        if (opcode == PUTSTATIC || opcode == PUTFIELD || opcode == ATHROW || opcode == MONITORENTER || opcode == MONITOREXIT) {
            return true;
        }
        return insn instanceof MethodInsnNode call && !isSafePrefixCall(call);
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

    private static InsnList collectPreservedSetters(ClassNode owner,
                                                    AbstractInsnNode start,
                                                    AbstractInsnNode endExclusive) {
        if (start == null || endExclusive == null) {
            return null;
        }
        InsnList result = new InsnList();
        for (AbstractInsnNode cursor = start; cursor != null && cursor != endExclusive; cursor = cursor.getNext()) {
            if (!(cursor instanceof MethodInsnNode call) || isSafePrefixCall(call)) {
                continue;
            }
            SetterValue value = setterValueBefore(owner, call);
            if (value == null) {
                return null;
            }
            value.append(result);
            result.add(new MethodInsnNode(call.getOpcode(), call.owner, call.name, call.desc, call.itf));
        }
        return result;
    }

    private static SetterValue setterValueBefore(ClassNode owner, MethodInsnNode call) {
        org.objectweb.asm.Type[] args = org.objectweb.asm.Type.getArgumentTypes(call.desc);
        if (call.getOpcode() != INVOKESTATIC
                || !call.owner.equals(owner.name)
                || args.length != 1
                || !org.objectweb.asm.Type.getReturnType(call.desc).equals(org.objectweb.asm.Type.VOID_TYPE)
                || !isSimpleStaticSetter(owner, call, args[0])) {
            return null;
        }

        org.objectweb.asm.Type expected = args[0];
        AbstractInsnNode cursor = AsmHelper.previousReal(call);
        int scanned = 0;
        while (cursor != null && scanned++ < 64) {
            if ((expected.getSort() == org.objectweb.asm.Type.ARRAY
                    || expected.getSort() == org.objectweb.asm.Type.OBJECT)
                    && cursor.getOpcode() == ACONST_NULL) {
                return SetterValue.nullValue();
            }
            if (expected.getSort() == org.objectweb.asm.Type.ARRAY && expected.getDimensions() == 1) {
                org.objectweb.asm.Type element = expected.getElementType();
                if (element.getSort() == org.objectweb.asm.Type.OBJECT
                        && cursor instanceof TypeInsnNode array
                        && array.getOpcode() == ANEWARRAY
                        && array.desc.equals(element.getInternalName())) {
                    Optional<Integer> size = AsmHelper.intValue(AsmHelper.previousReal(array));
                    if (size.isPresent()) {
                        return SetterValue.objectArray(size.get(), array.desc);
                    }
                }
                if (element.getSort() != org.objectweb.asm.Type.OBJECT
                        && cursor instanceof IntInsnNode array
                        && array.getOpcode() == NEWARRAY
                        && primitiveArrayMatches(expected.getDescriptor(), array.operand)) {
                    Optional<Integer> size = AsmHelper.intValue(AsmHelper.previousReal(array));
                    if (size.isPresent()) {
                        return SetterValue.primitiveArray(size.get(), array.operand);
                    }
                }
            }
            Optional<Object> constant = setterConstant(cursor, expected);
            if (constant.isPresent()) {
                return SetterValue.constant(constant.get());
            }
            cursor = AsmHelper.previousReal(cursor);
        }
        return null;
    }

    private static Optional<Object> setterConstant(AbstractInsnNode instruction, org.objectweb.asm.Type type) {
        return switch (type.getSort()) {
            case org.objectweb.asm.Type.BOOLEAN, org.objectweb.asm.Type.BYTE, org.objectweb.asm.Type.CHAR,
                    org.objectweb.asm.Type.SHORT, org.objectweb.asm.Type.INT ->
                    AsmHelper.intValue(instruction).map(value -> (Object) value);
            case org.objectweb.asm.Type.LONG -> AsmHelper.longValue(instruction).map(value -> (Object) value);
            case org.objectweb.asm.Type.FLOAT -> AsmHelper.floatValue(instruction).map(value -> (Object) value);
            case org.objectweb.asm.Type.DOUBLE -> AsmHelper.doubleValue(instruction).map(value -> (Object) value);
            case org.objectweb.asm.Type.OBJECT -> instruction instanceof LdcInsnNode ldc
                    && ldc.cst instanceof String ? Optional.of(ldc.cst) : Optional.empty();
            default -> Optional.empty();
        };
    }

    private record SetterValue(int kind, Object constant, int size, String element, int primitiveType) {
        private static final int CONSTANT = 0;
        private static final int NULL = 1;
        private static final int OBJECT_ARRAY = 2;
        private static final int PRIMITIVE_ARRAY = 3;

        static SetterValue constant(Object value) {
            return new SetterValue(CONSTANT, value, 0, null, 0);
        }

        static SetterValue nullValue() {
            return new SetterValue(NULL, null, 0, null, 0);
        }

        static SetterValue objectArray(int size, String element) {
            return new SetterValue(OBJECT_ARRAY, null, size, element, 0);
        }

        static SetterValue primitiveArray(int size, int primitiveType) {
            return new SetterValue(PRIMITIVE_ARRAY, null, size, null, primitiveType);
        }

        void append(InsnList instructions) {
            switch (kind) {
                case CONSTANT -> instructions.add(AsmHelper.pushConstant(constant));
                case NULL -> instructions.add(new InsnNode(ACONST_NULL));
                case OBJECT_ARRAY -> {
                    instructions.add(AsmHelper.pushConstant(size));
                    instructions.add(new TypeInsnNode(ANEWARRAY, element));
                }
                case PRIMITIVE_ARRAY -> {
                    instructions.add(AsmHelper.pushConstant(size));
                    instructions.add(new IntInsnNode(NEWARRAY, primitiveType));
                }
                default -> throw new IllegalStateException("Unknown setter value kind " + kind);
            }
        }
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
        Set<AbstractInsnNode> remaining = Collections.newSetFromMap(new IdentityHashMap<>());
        Collections.addAll(remaining, clinit.instructions.toArray());
        if (clinit.tryCatchBlocks != null) {
            clinit.tryCatchBlocks.removeIf(block -> !remaining.contains(block.start)
                    || !remaining.contains(block.end)
                    || !remaining.contains(block.handler));
        }
        if (clinit.localVariables != null) {
            clinit.localVariables.removeIf(local -> !remaining.contains(local.start)
                    || !remaining.contains(local.end));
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
