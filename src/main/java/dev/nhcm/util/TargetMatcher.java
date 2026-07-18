package dev.nhcm.util;

import org.objectweb.asm.tree.AnnotationNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.MethodNode;

import java.util.ArrayList;
import java.util.List;
import java.util.regex.Pattern;

public final class TargetMatcher {
    private final List<Rule> rules = new ArrayList<>();

    public void add(String rule) {
        String trimmed = rule == null ? "" : rule.trim();
        if (trimmed.isEmpty() || trimmed.startsWith("#")) {
            return;
        }
        rules.add(Rule.parse(trimmed));
    }

    public boolean isEmpty() {
        return rules.isEmpty();
    }

    public int size() {
        return rules.size();
    }

    public boolean matchesClass(ClassNode owner) {
        return matchesClass(owner.name, owner.visibleAnnotations, owner.invisibleAnnotations);
    }

    public boolean matchesClass(String owner) {
        return matchesClass(owner, null, null);
    }

    public boolean matchesField(ClassNode owner, FieldNode field) {
        return matchesField(owner.name, field.name, field.desc, field.visibleAnnotations, field.invisibleAnnotations);
    }

    public boolean matchesField(String owner, String name, String desc) {
        return matchesField(owner, name, desc, null, null);
    }

    public boolean matchesMethod(ClassNode owner, MethodNode method) {
        return matchesMethod(owner.name, method.name, method.desc, method.visibleAnnotations, method.invisibleAnnotations);
    }

    public boolean matchesMethod(String owner, String name, String desc) {
        return matchesMethod(owner, name, desc, null, null);
    }

    private boolean matchesClass(String owner,
                                 List<AnnotationNode> visibleAnnotations,
                                 List<AnnotationNode> invisibleAnnotations) {
        String normalizedOwner = normalizeClassName(owner);
        for (Rule rule : rules) {
            if (rule.type == RuleType.CLASS
                    && rule.matchesClass(normalizedOwner, visibleAnnotations, invisibleAnnotations)) {
                return true;
            }
        }
        return false;
    }

    private boolean matchesField(String owner,
                                 String name,
                                 String desc,
                                 List<AnnotationNode> visibleAnnotations,
                                 List<AnnotationNode> invisibleAnnotations) {
        String normalizedOwner = normalizeClassName(owner);
        for (Rule rule : rules) {
            if (rule.type == RuleType.FIELD
                    && rule.matchesMember(normalizedOwner, name, desc, visibleAnnotations, invisibleAnnotations)) {
                return true;
            }
        }
        return false;
    }

    private boolean matchesMethod(String owner,
                                  String name,
                                  String desc,
                                  List<AnnotationNode> visibleAnnotations,
                                  List<AnnotationNode> invisibleAnnotations) {
        String normalizedOwner = normalizeClassName(owner);
        for (Rule rule : rules) {
            if (rule.type == RuleType.METHOD
                    && rule.matchesMember(normalizedOwner, name, desc, visibleAnnotations, invisibleAnnotations)) {
                return true;
            }
        }
        return false;
    }

    private static String normalizeClassName(String name) {
        return name == null ? "" : name.replace('/', '.');
    }

    private enum RuleType {
        CLASS,
        FIELD,
        METHOD
    }

    private static final class Rule {
        private final RuleType type;
        private final Pattern classPattern;
        private final Pattern memberNamePattern;
        private final Pattern descPattern;
        private final Pattern annotationPattern;

        private Rule(RuleType type,
                     Pattern classPattern,
                     Pattern memberNamePattern,
                     Pattern descPattern,
                     Pattern annotationPattern) {
            this.type = type;
            this.classPattern = classPattern;
            this.memberNamePattern = memberNamePattern;
            this.descPattern = descPattern;
            this.annotationPattern = annotationPattern;
        }

        static Rule parse(String raw) {
            String[] parts = raw.trim().split("\\s+");
            if (parts.length == 1) {
                return new Rule(RuleType.CLASS, classPattern(parts[0]), null, null, null);
            }
            if (parts.length == 2) {
                if (isAnnotation(parts[0])) {
                    return new Rule(RuleType.CLASS, classPattern(parts[1]), null, null,
                            annotationPattern(parts[0]));
                }
                if (isMethodPattern(parts[1])) {
                    return parseMethod(parts[0], parts[1], null);
                }
                return new Rule(RuleType.FIELD, classPattern(parts[0]), wildcardToPattern(parts[1]),
                        wildcardToPattern("*"), null);
            }
            if (parts.length == 3) {
                if (isAnnotation(parts[1])) {
                    if (isMethodPattern(parts[2])) {
                        return parseMethod(parts[0], parts[2], annotationPattern(parts[1]));
                    }
                    return new Rule(RuleType.FIELD, classPattern(parts[0]), wildcardToPattern(parts[2]),
                            wildcardToPattern("*"), annotationPattern(parts[1]));
                }
                if (parts[2].startsWith("(")) {
                    return new Rule(RuleType.METHOD, classPattern(parts[0]), wildcardToPattern(parts[1]),
                            wildcardToPattern(parts[2]), null);
                }
                return new Rule(RuleType.FIELD, classPattern(parts[0]), wildcardToPattern(parts[1]),
                        wildcardToPattern(parts[2]), null);
            }
            throw new IllegalArgumentException("Invalid exclude rule: " + raw);
        }

        private static Rule parseMethod(String classPart, String memberPart, Pattern annotationPattern) {
            int start = memberPart.indexOf('(');
            int end = memberPart.indexOf(')');
            if (start <= 0 || end < start) {
                throw new IllegalArgumentException("Invalid method rule: " + classPart + " " + memberPart);
            }
            String methodName = memberPart.substring(0, start);
            String desc = memberPart.substring(start);
            return new Rule(RuleType.METHOD, classPattern(classPart), wildcardToPattern(methodName),
                    wildcardToPattern(desc), annotationPattern);
        }

        boolean matchesClass(String owner,
                             List<AnnotationNode> visibleAnnotations,
                             List<AnnotationNode> invisibleAnnotations) {
            return classPattern.matcher(owner).matches()
                    && matchesAnnotation(visibleAnnotations, invisibleAnnotations);
        }

        boolean matchesMember(String owner,
                              String name,
                              String desc,
                              List<AnnotationNode> visibleAnnotations,
                              List<AnnotationNode> invisibleAnnotations) {
            return classPattern.matcher(owner).matches()
                    && memberNamePattern.matcher(name).matches()
                    && descPattern.matcher(desc).matches()
                    && matchesAnnotation(visibleAnnotations, invisibleAnnotations);
        }

        private boolean matchesAnnotation(List<AnnotationNode> visibleAnnotations,
                                          List<AnnotationNode> invisibleAnnotations) {
            if (annotationPattern == null) {
                return true;
            }
            return matchesAnnotationList(visibleAnnotations) || matchesAnnotationList(invisibleAnnotations);
        }

        private boolean matchesAnnotationList(List<AnnotationNode> annotations) {
            if (annotations == null) {
                return false;
            }
            for (AnnotationNode annotation : annotations) {
                String normalized = normalizeAnnotation(annotation.desc);
                if (annotationPattern.matcher(normalized).matches()
                        || annotationPattern.matcher(simpleName(normalized)).matches()) {
                    return true;
                }
            }
            return false;
        }

        private static boolean isMethodPattern(String value) {
            return value.contains("(") && value.contains(")");
        }

        private static boolean isAnnotation(String value) {
            return value.startsWith("@");
        }

        private static Pattern classPattern(String wildcard) {
            return wildcardToPattern(normalizeClassName(wildcard));
        }

        private static Pattern annotationPattern(String annotation) {
            return wildcardToPattern(normalizeAnnotation(annotation.substring(1)));
        }

        private static String normalizeAnnotation(String annotation) {
            String normalized = annotation.replace('/', '.');
            if (normalized.startsWith("L") && normalized.endsWith(";")) {
                normalized = normalized.substring(1, normalized.length() - 1);
            }
            return normalized;
        }

        private static String simpleName(String name) {
            int index = name.lastIndexOf('.');
            return index < 0 ? name : name.substring(index + 1);
        }

        private static Pattern wildcardToPattern(String wildcard) {
            StringBuilder regex = new StringBuilder("^");
            for (int i = 0; i < wildcard.length(); i++) {
                char c = wildcard.charAt(i);
                if (c == '*') {
                    regex.append(".*");
                } else {
                    if ("\\.[]{}()+-^$?|".indexOf(c) >= 0) {
                        regex.append('\\');
                    }
                    regex.append(c);
                }
            }
            regex.append('$');
            return Pattern.compile(regex.toString());
        }
    }
}
