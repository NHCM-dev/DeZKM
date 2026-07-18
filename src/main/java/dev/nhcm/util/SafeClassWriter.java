package dev.nhcm.util;

import org.objectweb.asm.ClassWriter;
import org.objectweb.asm.tree.ClassNode;

import java.util.HashSet;
import java.util.Map;
import java.util.Set;

public final class SafeClassWriter extends ClassWriter {
    private final Map<String, ClassNode> classes;

    public SafeClassWriter(int flags, Map<String, ClassNode> classes) {
        super(flags);
        this.classes = classes;
    }

    @Override
    protected String getCommonSuperClass(String type1, String type2) {
        if (type1.equals(type2)) {
            return type1;
        }
        if (isAssignableFrom(type1, type2)) {
            return type1;
        }
        if (isAssignableFrom(type2, type1)) {
            return type2;
        }

        Set<String> supers = new HashSet<>();
        String current = type1;
        while (current != null) {
            supers.add(current);
            current = superName(current);
        }

        current = type2;
        while (current != null) {
            if (supers.contains(current)) {
                return current;
            }
            current = superName(current);
        }
        return "java/lang/Object";
    }

    private boolean isAssignableFrom(String parent, String child) {
        if (parent.equals(child) || parent.equals("java/lang/Object")) {
            return true;
        }
        String current = child;
        while ((current = superName(current)) != null) {
            if (parent.equals(current)) {
                return true;
            }
        }
        return false;
    }

    private String superName(String type) {
        ClassNode node = classes.get(type);
        if (node == null) {
            return "java/lang/Object".equals(type) ? null : "java/lang/Object";
        }
        return node.superName;
    }
}
