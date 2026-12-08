package dev.nhcm.transforms;

import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;

import java.util.ArrayList;
import java.util.List;

public final class ZkmDeepFixpointTransformer implements Transformer {
    private final int maxRounds;
    private final boolean decryptStrings;
    private final boolean decryptNumbers;
    private final boolean cleanFlow;
    private final boolean analyzeInvokeDynamic;

    public ZkmDeepFixpointTransformer(int maxRounds,
                                      boolean decryptStrings,
                                      boolean decryptNumbers,
                                      boolean cleanFlow,
                                      boolean analyzeInvokeDynamic) {
        this.maxRounds = maxRounds;
        this.decryptStrings = decryptStrings;
        this.decryptNumbers = decryptNumbers;
        this.cleanFlow = cleanFlow;
        this.analyzeInvokeDynamic = analyzeInvokeDynamic;
    }

    @Override
    public String name() {
        return "zkm-deep-fixpoint";
    }

    @Override
    public int transform(TransformContext context) throws Exception {
        List<Transformer> roundTransformers = roundTransformers();
        int total = 0;
        int completedRounds = 0;
        for (int round = 1; round <= maxRounds; round++) {
            int roundChanges = 0;
            for (Transformer transformer : roundTransformers) {
                int changes = transformer.transform(context);
                roundChanges += changes;
                if (context.options().debug && changes > 0) {
                    context.log().debug("deep-fixpoint round " + round + " " + transformer.name()
                            + " -> " + changes + " changes");
                }
            }
            total += roundChanges;
            completedRounds = round;
            if (roundChanges == 0) {
                break;
            }
        }
        if (context.options().verbose && total > 0) {
            context.note("ZKM deep fixpoint: " + total + " cascading changes across "
                    + completedRounds + " rounds.");
        }
        return total;
    }

    private List<Transformer> roundTransformers() {
        List<Transformer> transformers = new ArrayList<>();
        transformers.add(new StaticFieldInlinerTransformer());
        transformers.add(new ZkmKnownArrayInlineTransformer());
        transformers.add(new ZkmAccessorCleanupTransformer());
        transformers.add(new ZkmInlineFixpointTransformer(8));
        if (decryptStrings) {
            transformers.add(new ZkmStringTransformer());
            transformers.add(new PeepholeCleanupTransformer());
            transformers.add(new ZkmStaticTailPruneTransformer());
            transformers.add(new ZkmKnownArrayInlineTransformer());
            transformers.add(new ZkmAccessorCleanupTransformer());
        }
        if (decryptNumbers) {
            transformers.add(new ZkmNumberTransformer());
            transformers.add(new ZkmStaticScalarTailTransformer());
        }
        if (decryptStrings || decryptNumbers) {
            transformers.add(new ZkmEnhancedIndyTransformer());
        }
        if (decryptNumbers) {
            transformers.add(new ZkmKnownArrayInlineTransformer());
            transformers.add(new ZkmAccessorCleanupTransformer());
            transformers.add(new ZkmInlineFixpointTransformer(4));
        }
        if (cleanFlow) {
            transformers.add(new ZkmControlFieldTransformer());
            transformers.add(new ZkmFlowTransformer());
            transformers.add(new ZkmExceptionTrapCleanupTransformer());
        }
        if (analyzeInvokeDynamic) {
            transformers.add(new InvokeDynamicReferenceTransformer());
            transformers.add(new ZkmInlineFixpointTransformer(4));
        }
        transformers.add(new StaticInitializerRebuildTransformer());
        transformers.add(new ZkmStaticTailPruneTransformer());
        transformers.add(new StaticConstantPromoteTransformer());
        if (cleanFlow) {
            transformers.add(new ZkmExceptionTrapCleanupTransformer());
        }
        transformers.add(new DeadZkmArtifactTransformer());
        transformers.add(new PeepholeCleanupTransformer());
        return transformers;
    }
}
