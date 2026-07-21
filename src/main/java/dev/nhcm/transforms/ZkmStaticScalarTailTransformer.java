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
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.List;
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
        for (JarClass jarClass : context.classes()) {
            ClassNode owner = jarClass.node();
            if (context.isClassExcluded(owner)) {
                continue;
            }
            MethodNode clinit = findClinit(owner);
            if (clinit == null || context.isMethodExcluded(owner, clinit)) {
                continue;
            }
            Tail tail = findTail(context, owner, clinit);
            if (tail == null) {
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
            changes++;
        }
        if (context.options().verbose && changes > 0) {
            context.note("ZKM scalar tails: decoded " + changes + " legacy static long assignments.");
        }
        return changes;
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
}
