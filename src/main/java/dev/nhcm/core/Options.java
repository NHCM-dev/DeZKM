package dev.nhcm.core;

import dev.nhcm.util.TargetMatcher;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;

public final class Options {
    public boolean executeIsolatedCode = true;
    public boolean cleanFlow = true;
    public boolean decryptStrings = true;
    public boolean decryptNumbers = true;
    public boolean analyzeInvokeDynamic = true;
    public boolean closedWorld = false;
    public boolean verbose = false;
    public boolean debug = false;
    public boolean quiet = false;
    public boolean continueOnError = false;
    public Path logFile = null;
    public final TargetMatcher excludes = new TargetMatcher();
    public final List<String> excludeRules = new ArrayList<>();

    public static Options defaults() {
        return new Options();
    }

    public void addExclude(String rule) {
        excludes.add(rule);
        String trimmed = rule == null ? "" : rule.trim();
        if (!trimmed.isEmpty() && !trimmed.startsWith("#")) {
            excludeRules.add(trimmed);
        }
    }
}
