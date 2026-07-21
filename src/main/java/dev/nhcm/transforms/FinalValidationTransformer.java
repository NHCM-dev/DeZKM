package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.tree.ClassNode;

import java.util.List;

/** Restores a class when a transform created malformed stack flow or metadata. */
public final class FinalValidationTransformer implements Transformer {
    @Override
    public String name() {
        return "bytecode-validation";
    }

    @Override
    public int transform(TransformContext context) {
        int restored = 0;
        int reported = 0;
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            List<BytecodeValidator.Issue> issues = BytecodeValidator.validate(jarClass.node());
            if (issues.isEmpty()) {
                continue;
            }
            byte[] original = context.originalClassBytes().get(jarClass.node().name);
            if (original == null) {
                context.log().warn("Validation failed without original bytes for " + jarClass.node().name
                        + ": " + issues.get(0).message());
                continue;
            }
            if (reported++ < 20) {
                BytecodeValidator.Issue first = issues.get(0);
                context.log().warn("Restoring invalid transformed class " + jarClass.node().name
                        + " (" + first.location() + ": " + first.message() + ")");
            }
            ClassNode restoredNode = new ClassNode();
            new ClassReader(original).accept(restoredNode, ClassReader.SKIP_FRAMES);
            jarClass.replaceNode(restoredNode);
            context.markSafetyRestored(restoredNode.name);
            restored++;
        }
        if (restored > 0) {
            context.note("Bytecode validation restored " + restored
                    + " classes to their original bytes after unsafe transformations.");
        }
        return restored;
    }
}
