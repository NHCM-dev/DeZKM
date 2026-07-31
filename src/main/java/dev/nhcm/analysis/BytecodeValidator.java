package dev.nhcm.analysis;

import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;
import org.objectweb.asm.tree.LookupSwitchInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.TableSwitchInsnNode;
import org.objectweb.asm.tree.TryCatchBlockNode;
import org.objectweb.asm.tree.analysis.Analyzer;
import org.objectweb.asm.tree.analysis.AnalyzerException;
import org.objectweb.asm.tree.analysis.BasicValue;
import org.objectweb.asm.tree.analysis.BasicVerifier;

import java.util.ArrayList;
import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Set;

public final class BytecodeValidator {
    private BytecodeValidator() {
    }

    public static List<Issue> validate(ClassNode owner) {
        List<Issue> issues = new ArrayList<>();
        for (MethodNode method : owner.methods) {
            if (method.instructions == null || method.instructions.size() == 0) {
                continue;
            }
            issues.addAll(validateMethod(owner, method));
        }
        return issues;
    }

    public static List<Issue> validateMethod(ClassNode owner, MethodNode method) {
        if (method.instructions == null || method.instructions.size() == 0) {
            return List.of();
        }
        List<Issue> issues = new ArrayList<>();
        validateTargets(owner, method, issues);
        try {
            Analyzer<BasicValue> analyzer = new Analyzer<>(new BasicVerifier());
            analyzer.analyze(owner.name, method);
        } catch (AnalyzerException | RuntimeException exception) {
            issues.add(new Issue(owner.name, method.name, method.desc,
                    exception.getClass().getSimpleName() + ": " + safeMessage(exception)));
        }
        return issues;
    }

    private static void validateTargets(ClassNode owner, MethodNode method, List<Issue> issues) {
        Set<AbstractInsnNode> members = Collections.newSetFromMap(new IdentityHashMap<>());
        Collections.addAll(members, method.instructions.toArray());
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof JumpInsnNode jump) {
                requireLabel(owner, method, jump.label, members, "jump", issues);
            } else if (insn instanceof TableSwitchInsnNode table) {
                requireLabel(owner, method, table.dflt, members, "tableswitch default", issues);
                for (LabelNode label : table.labels) {
                    requireLabel(owner, method, label, members, "tableswitch case", issues);
                }
            } else if (insn instanceof LookupSwitchInsnNode lookup) {
                requireLabel(owner, method, lookup.dflt, members, "lookupswitch default", issues);
                for (LabelNode label : lookup.labels) {
                    requireLabel(owner, method, label, members, "lookupswitch case", issues);
                }
            }
        }
        if (method.tryCatchBlocks != null) {
            for (TryCatchBlockNode block : method.tryCatchBlocks) {
                requireLabel(owner, method, block.start, members, "try start", issues);
                requireLabel(owner, method, block.end, members, "try end", issues);
                requireLabel(owner, method, block.handler, members, "try handler", issues);
            }
        }
    }

    private static void requireLabel(ClassNode owner,
                                     MethodNode method,
                                     LabelNode label,
                                     Set<AbstractInsnNode> members,
                                     String kind,
                                     List<Issue> issues) {
        if (label == null || !members.contains(label)) {
            issues.add(new Issue(owner.name, method.name, method.desc, "dangling " + kind + " label"));
        }
    }

    private static String safeMessage(Throwable throwable) {
        return throwable.getMessage() == null ? "no message" : throwable.getMessage();
    }

    public record Issue(String owner, String method, String desc, String message) {
        public String location() {
            return owner + "." + method + desc;
        }
    }
}
