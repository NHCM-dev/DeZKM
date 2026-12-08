package dev.nhcm.transforms;

import dev.nhcm.analysis.ReferenceCounter;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.HashMap;
import java.util.List;
import java.util.Map;

/** Discards unused members of proven or structurally identified ZKM sentinel fields. */
public final class ZkmSentinelCleanupTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-sentinel-cleanup";
    }

    @Override
    public int transform(TransformContext context) {
        if (!context.options().closedWorld) {
            return 0;
        }
        Map<String, Sentinel> sentinels = new HashMap<>();
        int initializers = 0;
        for (JarClass jar : context.classes()) {
            ClassNode owner = jar.node();
            if (context.isClassExcluded(owner) || context.isSafetyRestored(owner.name)) {
                continue;
            }
            for (FieldNode field : owner.fields) {
                if ((field.access & (ACC_STATIC | ACC_VOLATILE)) != ACC_STATIC
                        || context.isFieldExcluded(owner, field)
                        || Type.getType(field.desc).getSize() != 1) {
                    continue;
                }
                String key = ReferenceCounter.fieldKey(owner.name, field.name, field.desc);
                Sentinel sentinel = new Sentinel(owner, field);
                MethodNode clinit = context.findMethod(owner.name, "<clinit>", "()V").orElse(null);
                boolean selfGuard = context.options().cleanFlow && clinit != null
                        && !context.isMethodExcluded(owner, clinit)
                        && isSelfGuardedInitializer(context, sentinel, clinit);
                if (selfGuard) {
                    owner.methods.remove(clinit);
                    initializers++;
                }
                if (selfGuard || context.controlFields().containsKey(key)) {
                    sentinels.put(key, sentinel);
                }
            }
        }
        if (sentinels.isEmpty()) {
            return initializers;
        }

        int reads = removeDiscardedReads(context, sentinels);
        ReferenceCounter.Usage usage = ReferenceCounter.scan(context);
        int getters = 0;
        for (JarClass jar : context.classes()) {
            ClassNode owner = jar.node();
            var methods = owner.methods.iterator();
            while (methods.hasNext()) {
                MethodNode method = methods.next();
                if (!plainAccessor(method) || context.isMethodExcluded(owner, method)
                        || context.isSafetyRestored(owner.name) || usage.methodCalls(owner.name, method.name, method.desc) != 0) {
                    continue;
                }
                List<AbstractInsnNode> body = AsmHelper.realInstructions(method);
                if (body.size() == 2 && body.get(0) instanceof FieldInsnNode read && read.getOpcode() == GETSTATIC
                        && read.owner.equals(owner.name) && sentinels.containsKey(fieldKey(read))
                        && method.desc.equals("()" + read.desc)
                        && body.get(1).getOpcode() == Type.getType(read.desc).getOpcode(IRETURN)) {
                    methods.remove();
                    getters++;
                }
            }
        }

        usage = ReferenceCounter.scan(context);
        int deadStores = 0;
        int fields = 0;
        for (Sentinel sentinel : sentinels.values()) {
            ClassNode owner = sentinel.owner;
            FieldNode field = sentinel.field;
            if (!inertInitialization(owner) || usage.fieldReads(owner.name, field.name, field.desc) != 0) {
                continue;
            }
            int writes = usage.fieldWrites(owner.name, field.name, field.desc);
            if (writes == 0) {
                owner.fields.remove(field);
                fields++;
                continue;
            }
            // A single owned setter must account for every store and every invocation.
            if (writes != 1) {
                continue;
            }
            MethodNode setter = owner.methods.stream()
                    .filter(method -> !context.isMethodExcluded(owner, method) && isSetter(sentinel, method))
                    .findFirst().orElse(null);
            if (setter == null) {
                continue;
            }
            Map<MethodNode, List<MethodInsnNode>> calls = directCalls(context, owner.name, setter);
            if (calls == null || calls.values().stream().mapToInt(List::size).sum()
                    != usage.methodCalls(owner.name, setter.name, setter.desc)) {
                continue;
            }
            for (var entry : calls.entrySet()) {
                for (MethodInsnNode call : entry.getValue()) {
                    entry.getKey().instructions.set(call, new InsnNode(POP));
                    deadStores++;
                }
            }
            owner.methods.remove(setter);
            owner.fields.remove(field);
            fields++;
        }
        int changes = initializers + reads + getters + deadStores + fields;
        if (changes != 0 && context.options().verbose) {
            context.note("ZKM sentinel cleanup: removed " + initializers + " dormant initializers, " + getters
                    + " unused getters, " + reads + " discarded reads, " + deadStores + " dead setter calls, and "
                    + fields + " fields.");
        }
        return changes;
    }

    private static boolean isSelfGuardedInitializer(TransformContext context, Sentinel sentinel, MethodNode method) {
        if (!hasPlainSuperclass(sentinel.owner) || sentinel.field.value != null || !noHandlers(method)) {
            return false;
        }
        List<AbstractInsnNode> code = AsmHelper.realInstructions(method);
        if (code.size() != 5 || !(code.get(0) instanceof FieldInsnNode read) || read.getOpcode() != GETSTATIC
                || !matches(sentinel, read) || !(code.get(1) instanceof JumpInsnNode branch)
                || AsmHelper.nextReal(branch.label) != code.get(4) || code.get(4).getOpcode() != RETURN
                || !(code.get(3) instanceof MethodInsnNode call) || call.getOpcode() != INVOKESTATIC
                || !call.owner.equals(sentinel.owner.name) || !(code.get(2) instanceof LdcInsnNode literal)
                || !(literal.cst instanceof String) || branch.getOpcode() != IFNULL
                || !sentinel.field.desc.equals("Ljava/lang/String;")) {
            return false;
        }
        return context.findMethod(call.owner, call.name, call.desc)
                .filter(setter -> !context.isMethodExcluded(sentinel.owner, setter) && isSetter(sentinel, setter))
                .isPresent();
    }

    private static int removeDiscardedReads(TransformContext context, Map<String, Sentinel> sentinels) {
        int removed = 0;
        for (JarClass jar : context.classes()) {
            ClassNode owner = jar.node();
            for (MethodNode method : owner.methods) {
                if (context.isMethodExcluded(owner, method) || context.isSafetyRestored(owner.name)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof FieldInsnNode field) || field.getOpcode() != GETSTATIC) {
                        continue;
                    }
                    Sentinel sentinel = sentinels.get(fieldKey(field));
                    if (sentinel == null || !inertInitialization(sentinel.owner)) {
                        continue;
                    }
                    AbstractInsnNode pop = field.getNext();
                    if (pop instanceof VarInsnNode load && load.getOpcode() == ALOAD
                            && load.getNext() instanceof MethodInsnNode call && call.getOpcode() == INVOKESPECIAL
                            && call.name.equals("<init>") && call.desc.equals("()V")) {
                        pop = call.getNext();
                    }
                    if (pop != null && pop.getOpcode() == POP) {
                        method.instructions.remove(pop);
                        method.instructions.remove(field);
                        removed++;
                    }
                }
            }
        }
        return removed;
    }

    private static Map<MethodNode, List<MethodInsnNode>> directCalls(TransformContext context,
                                                                    String target, MethodNode setter) {
        Map<MethodNode, List<MethodInsnNode>> calls = new HashMap<>();
        for (JarClass jar : context.classes()) {
            ClassNode owner = jar.node();
            for (MethodNode method : owner.methods) {
                for (AbstractInsnNode insn : method.instructions) {
                    if (insn instanceof MethodInsnNode call && call.getOpcode() == INVOKESTATIC
                            && call.owner.equals(target) && call.name.equals(setter.name) && call.desc.equals(setter.desc)) {
                        if (context.isMethodExcluded(owner, method) || context.isSafetyRestored(owner.name)) {
                            return null;
                        }
                        calls.computeIfAbsent(method, ignored -> new java.util.ArrayList<>()).add(call);
                    }
                }
            }
        }
        return calls;
    }

    private static boolean isSetter(Sentinel sentinel, MethodNode method) {
        if (!plainAccessor(method) || !method.desc.equals("(" + sentinel.field.desc + ")V")) {
            return false;
        }
        List<AbstractInsnNode> code = AsmHelper.realInstructions(method);
        return code.size() == 3 && code.get(0) instanceof VarInsnNode load && load.var == 0
                && load.getOpcode() == Type.getType(sentinel.field.desc).getOpcode(ILOAD)
                && code.get(1) instanceof FieldInsnNode store && store.getOpcode() == PUTSTATIC
                && matches(sentinel, store) && code.get(2).getOpcode() == RETURN;
    }

    private static boolean plainAccessor(MethodNode method) {
        return (method.access & (ACC_STATIC | ACC_NATIVE | ACC_ABSTRACT | ACC_SYNCHRONIZED)) == ACC_STATIC
                && noHandlers(method) && !method.name.startsWith("<");
    }

    private static boolean noHandlers(MethodNode method) {
        return method.tryCatchBlocks == null || method.tryCatchBlocks.isEmpty();
    }

    private static boolean hasPlainSuperclass(ClassNode owner) {
        return "java/lang/Object".equals(owner.superName) && owner.interfaces.isEmpty();
    }

    private static boolean inertInitialization(ClassNode owner) {
        return hasPlainSuperclass(owner) && owner.methods.stream().noneMatch(method -> method.name.equals("<clinit>"));
    }

    private static boolean matches(Sentinel sentinel, FieldInsnNode field) {
        return field.owner.equals(sentinel.owner.name) && field.name.equals(sentinel.field.name)
                && field.desc.equals(sentinel.field.desc);
    }

    private static String fieldKey(FieldInsnNode field) {
        return ReferenceCounter.fieldKey(field.owner, field.name, field.desc);
    }

    private record Sentinel(ClassNode owner, FieldNode field) {
    }
}
