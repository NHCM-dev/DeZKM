package dev.nhcm.transforms;

import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;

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
            changes += locals.transform(context);
            changes += constants.transform(context);
            changes += parameters.transform(context);
            total += changes;
            if (changes == 0) {
                break;
            }
        }
        return total;
    }
}
