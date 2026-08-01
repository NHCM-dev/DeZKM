package dev.nhcm.core;

import dev.nhcm.util.SafeClassWriter;
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.ClassWriter;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.ClassNode;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.nio.file.Files;
import java.nio.file.StandardCopyOption;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Enumeration;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.jar.JarEntry;
import java.util.jar.JarFile;
import java.util.jar.JarOutputStream;

public final class JarIO {
    private JarIO() {
    }

    public static TransformContext read(Path input, Path output, Options options, DeZKMLog log) throws IOException {
        Map<String, JarClass> classes = TransformContext.newClassMap();
        List<JarResource> resources = new ArrayList<>();
        Map<String, byte[]> originalClassBytes = new LinkedHashMap<>();

        log.info("Reading jar: " + input.toAbsolutePath());
        int classEntries = 0;
        int resourceEntries = 0;
        try (JarFile jar = new JarFile(input.toFile())) {
            Enumeration<JarEntry> entries = jar.entries();
            while (entries.hasMoreElements()) {
                JarEntry entry = entries.nextElement();
                if (entry.isDirectory()) {
                    continue;
                }

                byte[] bytes;
                try (InputStream in = jar.getInputStream(entry)) {
                    bytes = readAll(in);
                }

                if (entry.getName().endsWith(".class")) {
                    try {
                        ClassNode node = new ClassNode();
                        ClassReader reader = new ClassReader(bytes);
                        reader.accept(node, ClassReader.SKIP_FRAMES);
                        classes.put(node.name, new JarClass(entry.getName(), node));
                        originalClassBytes.put(node.name, bytes);
                        classEntries++;
                    } catch (RuntimeException exception) {
                        throw new IOException("Failed to read class entry " + entry.getName(), exception);
                    }
                } else {
                    resources.add(new JarResource(entry.getName(), bytes));
                    resourceEntries++;
                }
            }
        }
        log.info("Read jar entries: " + classEntries + " classes, " + resourceEntries + " resources");

        return new TransformContext(input, output, options, log, classes, resources, originalClassBytes);
    }

    public static void write(TransformContext context) throws IOException {
        Path parent = context.output().getParent();
        if (parent != null) {
            Files.createDirectories(parent);
        }

        Path tempOutput = temporaryOutput(context.output());
        context.log().info("Writing jar: " + context.output().toAbsolutePath());
        int resourceCount = 0;
        int classCount = 0;
        int restoredClasses = 0;
        int legacyMaxsClasses = 0;
        int strippedSignatures = 0;
        Set<String> written = new HashSet<>();
        try (JarOutputStream out = new JarOutputStream(Files.newOutputStream(tempOutput))) {
            for (JarResource resource : context.resources()) {
                if (isSignatureEntry(resource.entryName())) {
                    strippedSignatures++;
                    continue;
                }
                if (written.add(resource.entryName())) {
                    JarEntry entry = new JarEntry(resource.entryName());
                    out.putNextEntry(entry);
                    out.write(resource.bytes());
                    out.closeEntry();
                    resourceCount++;
                }
            }

            Map<String, ClassNode> hierarchy = new HashMap<>();
            for (JarClass jarClass : context.classes()) {
                hierarchy.put(jarClass.node().name, jarClass.node());
            }

            for (JarClass jarClass : context.classes()) {
                String entryName = jarClass.entryName();
                if (!written.add(entryName)) {
                    continue;
                }

                byte[] classBytes;
                byte[] originalBytes = context.originalClassBytes().get(jarClass.node().name);
                if ((context.isClassExcluded(jarClass) || context.isSafetyRestored(jarClass.node().name))
                        && originalBytes != null) {
                    classBytes = originalBytes;
                } else {
                    try {
                        SafeClassWriter writer = new SafeClassWriter(ClassWriter.COMPUTE_FRAMES | ClassWriter.COMPUTE_MAXS, hierarchy);
                        jarClass.node().accept(writer);
                        classBytes = writer.toByteArray();
                    } catch (Throwable throwable) {
                        if (jarClass.node().version <= Opcodes.V1_6 && isLegacySubroutineFailure(throwable)) {
                            SafeClassWriter writer = new SafeClassWriter(ClassWriter.COMPUTE_MAXS, hierarchy);
                            jarClass.node().accept(writer);
                            classBytes = writer.toByteArray();
                            legacyMaxsClasses++;
                            context.log().debug("Used legacy maxs writer for " + jarClass.node().name
                                    + " because the class contains JSR/RET bytecode");
                        } else {
                        if (originalBytes == null) {
                            throw new IOException("Frame recompute failed for " + jarClass.node().name
                                    + " and no original class is available", throwable);
                        }
                        classBytes = originalBytes;
                        restoredClasses++;
                        context.note("Frame recompute failed for " + jarClass.node().name
                                + "; restored the original class instead of writing unsafe frames: "
                                + throwable.getClass().getSimpleName());
                        context.log().debug("Frame recompute failed for " + jarClass.node().name + ": "
                                + throwable.getClass().getSimpleName() + " " + safeMessage(throwable));
                        }
                    }
                }
                JarEntry entry = new JarEntry(entryName);
                out.putNextEntry(entry);
                out.write(classBytes);
                out.closeEntry();
                classCount++;
            }
        } catch (IOException | RuntimeException exception) {
            deleteQuietly(tempOutput, context.log());
            throw exception;
        }
        try {
            Files.move(tempOutput, context.output(), StandardCopyOption.REPLACE_EXISTING);
        } catch (IOException exception) {
            deleteQuietly(tempOutput, context.log());
            throw exception;
        }
        context.log().info("Wrote jar entries: " + classCount + " classes, " + resourceCount
                + " resources, " + legacyMaxsClasses + " legacy maxs writes, "
                + restoredClasses + " safety restores, " + strippedSignatures
                + " stale signature files removed");
        if (strippedSignatures > 0) {
            context.note("Removed " + strippedSignatures
                    + " stale JAR signature files after rewriting class bytes.");
        }
    }

    static boolean isSignatureEntry(String entryName) {
        if (entryName == null) {
            return false;
        }
        String normalized = entryName.replace('\\', '/').toUpperCase(Locale.ROOT);
        if (!normalized.startsWith("META-INF/")) {
            return false;
        }
        String leaf = normalized.substring("META-INF/".length());
        return !leaf.contains("/")
                && (leaf.endsWith(".SF")
                || leaf.endsWith(".RSA")
                || leaf.endsWith(".DSA")
                || leaf.endsWith(".EC")
                || leaf.startsWith("SIG-"));
    }

    private static Path temporaryOutput(Path output) {
        Path fileName = output.getFileName();
        String name = fileName == null ? "dezkm-output.jar" : fileName.toString();
        Path parent = output.getParent();
        Path temp = Path.of(name + ".tmp");
        return parent == null ? temp : parent.resolve(temp);
    }

    private static void deleteQuietly(Path path, DeZKMLog log) {
        try {
            Files.deleteIfExists(path);
        } catch (IOException exception) {
            log.warn("Could not delete temporary output " + path.toAbsolutePath() + ": " + safeMessage(exception));
        }
    }

    private static String safeMessage(Throwable throwable) {
        return throwable.getMessage() == null ? "no message" : throwable.getMessage();
    }

    private static boolean isLegacySubroutineFailure(Throwable throwable) {
        String message = throwable.getMessage();
        return message != null && message.contains("JSR/RET");
    }

    private static byte[] readAll(InputStream in) throws IOException {
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        byte[] buffer = new byte[8192];
        int read;
        while ((read = in.read(buffer)) != -1) {
            out.write(buffer, 0, read);
        }
        return out.toByteArray();
    }
}
