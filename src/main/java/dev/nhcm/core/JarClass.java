package dev.nhcm.core;

import org.objectweb.asm.tree.ClassNode;

public final class JarClass {
    private final String entryName;
    private ClassNode node;

    public JarClass(String entryName, ClassNode node) {
        this.entryName = entryName;
        this.node = node;
    }

    public String entryName() {
        return entryName;
    }

    public ClassNode node() {
        return node;
    }

    public void replaceNode(ClassNode node) {
        if (node == null) {
            throw new IllegalArgumentException("node");
        }
        this.node = node;
    }
}
