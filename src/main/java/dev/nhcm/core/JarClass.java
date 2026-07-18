package dev.nhcm.core;

import org.objectweb.asm.tree.ClassNode;

public final class JarClass {
    private final String entryName;
    private final ClassNode node;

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
}
