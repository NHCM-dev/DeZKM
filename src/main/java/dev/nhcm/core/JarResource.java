package dev.nhcm.core;

public final class JarResource {
    private final String entryName;
    private final byte[] bytes;

    public JarResource(String entryName, byte[] bytes) {
        this.entryName = entryName;
        this.bytes = bytes;
    }

    public String entryName() {
        return entryName;
    }

    public byte[] bytes() {
        return bytes;
    }
}
