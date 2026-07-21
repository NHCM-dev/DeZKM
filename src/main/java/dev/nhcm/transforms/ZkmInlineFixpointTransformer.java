package dev.nhcm.transforms;

import dev.nhcm.analysis.BytecodeValidator;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;

import java.util.LinkedHashSet;
import java.util.Set;

public final class ZkmInlineFixpointTransformer implements Transformer {
    private final int maxRounds;
    private final LocalConstantTransformer locals = new LocalConstantTransformer();
    private final ConstantFolderTransformer constants = new ConstantFolderTransformer();
    private final ZkmMethodParameterTransformer parameters = new ZkmMethodParameterTransformer();

    public ZkmInlineFixpointTransformer() {
        this(8);
    }

    public ZkmInlineFixpointTransformer(int maxRounds) {
        this.maxRounds = maxRounds;
    }

    @Override
    public String name() {
        return "zkm-inline-fixpoint";
    }

    @Override
    public int transform(TransformContext context) throws Exception {
        int total = 0;
        for (int round = 0; round < maxRounds; round++) {
            int changes = 0;
            changes += run(context, round, locals);
            changes += run(context, round, constants);
            changes += run(context, round, parameters);
            total += changes;
            if (changes == 0) {
                break;
            }
        }
        return total;
    }

    private static int run(TransformContext context, int round, Transformer transformer) throws Exception {
        Set<String> before = context.options().debug ? failures(context) : Set.of();
        int changes = transformer.transform(context);
        if (context.options().debug && changes > 0) {
            Set<String> introduced = failures(context);
            introduced.removeAll(before);
            if (!introduced.isEmpty()) {
                context.log().debug("inline-fixpoint round " + (round + 1) + " " + transformer.name()
                        + " introduced validation failures: " + introduced);
            }
        }
        return changes;
    }

    private static Set<String> failures(TransformContext context) {
        Set<String> result = new LinkedHashSet<>();
        for (JarClass jarClass : context.classes()) {
            if (!context.isClassExcluded(jarClass)) {
                for (BytecodeValidator.Issue issue : BytecodeValidator.validate(jarClass.node())) {
                    result.add(issue.location());
                }
            }
        }
        return result;
    }
}
