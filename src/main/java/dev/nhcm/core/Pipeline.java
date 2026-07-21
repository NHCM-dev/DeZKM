package dev.nhcm.core;

import dev.nhcm.analysis.BytecodeValidator;

import java.util.ArrayList;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;

public final class Pipeline {
    private final List<Transformer> transformers = new ArrayList<>();

    public Pipeline add(Transformer transformer) {
        if (transformer != null) {
            transformers.add(transformer);
        }
        return this;
    }

    public List<Result> run(TransformContext context) throws Exception {
        List<Result> results = new ArrayList<>();
        Set<String> validationState = context.options().debug ? validationFailures(context) : Set.of();
        for (Transformer transformer : transformers) {
            long started = System.nanoTime();
            context.log().info("Starting transformer: " + transformer.name());
            int changes = 0;
            Throwable error = null;
            boolean success = false;
            try {
                changes = transformer.transform(context);
                success = true;
            } catch (Throwable throwable) {
                error = throwable;
                context.log().error("Transformer failed: " + transformer.name() + " (" + throwable.getClass().getSimpleName()
                        + ": " + safeMessage(throwable) + ")", throwable);
                context.note("Transformer failed: " + transformer.name() + " - "
                        + throwable.getClass().getSimpleName() + ": " + safeMessage(throwable));
                if (!context.options().continueOnError) {
                    long elapsedMs = (System.nanoTime() - started) / 1_000_000L;
                    results.add(new Result(transformer.name(), changes, elapsedMs, false, error));
                    throw new PipelineException(transformer.name(), throwable);
                }
            }
            long elapsedMs = (System.nanoTime() - started) / 1_000_000L;
            if (success) {
                context.log().info(String.format("Finished transformer: %s, %,d changes, %d ms",
                        transformer.name(), changes, elapsedMs));
                if (context.options().debug && !transformer.name().equals("bytecode-validation")) {
                    Set<String> nextState = validationFailures(context);
                    Set<String> introduced = new LinkedHashSet<>(nextState);
                    introduced.removeAll(validationState);
                    Set<String> repaired = new LinkedHashSet<>(validationState);
                    repaired.removeAll(nextState);
                    if (!introduced.isEmpty() || !repaired.isEmpty()) {
                        context.log().debug("Validation delta after " + transformer.name()
                                + ": introduced=" + summarized(introduced)
                                + ", repaired=" + summarized(repaired));
                    }
                    validationState = nextState;
                }
            } else {
                context.log().warn("Continuing after failed transformer: " + transformer.name());
            }
            results.add(new Result(transformer.name(), changes, elapsedMs, success, error));
        }
        return results;
    }

    private static Set<String> validationFailures(TransformContext context) {
        Set<String> failures = new LinkedHashSet<>();
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (BytecodeValidator.Issue issue : BytecodeValidator.validate(jarClass.node())) {
                failures.add(issue.location());
            }
        }
        return failures;
    }

    private static String summarized(Set<String> values) {
        if (values.isEmpty()) {
            return "[]";
        }
        List<String> sample = new ArrayList<>(values);
        int limit = Math.min(12, sample.size());
        String suffix = sample.size() > limit ? ", ... +" + (sample.size() - limit) : "";
        return sample.subList(0, limit) + suffix;
    }

    private static String safeMessage(Throwable throwable) {
        return throwable.getMessage() == null ? "no message" : throwable.getMessage();
    }

    public static final class Result {
        public final String name;
        public final int changes;
        public final long elapsedMs;
        public final boolean success;
        public final Throwable error;

        public Result(String name, int changes, long elapsedMs, boolean success, Throwable error) {
            this.name = name;
            this.changes = changes;
            this.elapsedMs = elapsedMs;
            this.success = success;
            this.error = error;
        }
    }

    public static final class PipelineException extends Exception {
        public PipelineException(String transformerName, Throwable cause) {
            super("Transformer failed: " + transformerName, cause);
        }
    }
}
