package dev.nhcm.core;

import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.Opcodes;

import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.LinkedHashSet;
import java.util.Set;

public final class TransformContext {
    private final Path input;
    private final Path output;
    private final Options options;
    private final DeZKMLog log;
    private final Map<String, JarClass> classes;
    private final List<JarResource> resources;
    private final KnownValueStore knownValues = new KnownValueStore();
    private final Map<String, byte[]> originalClassBytes;
    private final List<String> notes = new ArrayList<>();
    private final Set<String> safetyRestoredClasses = new LinkedHashSet<>();
    private final Set<String> zkmArtifactFields = new LinkedHashSet<>();
    private final Set<String> zkmArtifactFieldPatterns = new LinkedHashSet<>();
    private final Set<String> zkmArtifactMethods = new LinkedHashSet<>();
    private final Set<String> generatedHelpers = new LinkedHashSet<>();
    private final Set<String> generatedDesOwners = new LinkedHashSet<>();
    private final Set<String> mpcHelperClasses = new LinkedHashSet<>();
    private final Set<String> mpcKeyFields = new LinkedHashSet<>();
    private final Set<String> rebuiltStaticPoolClasses = new LinkedHashSet<>();
    private final Map<String, Object> controlFields = new LinkedHashMap<>();

    public TransformContext(Path input,
                            Path output,
                            Options options,
                            DeZKMLog log,
                            Map<String, JarClass> classes,
                            List<JarResource> resources,
                            Map<String, byte[]> originalClassBytes) {
        this.input = input;
        this.output = output;
        this.options = options;
        this.log = log;
        this.classes = classes;
        this.resources = resources;
        this.originalClassBytes = originalClassBytes;
    }

    public Path input() {
        return input;
    }

    public Path output() {
        return output;
    }

    public Options options() {
        return options;
    }

    public DeZKMLog log() {
        return log;
    }

    public Collection<JarClass> classes() {
        return classes.values();
    }

    public Map<String, JarClass> classMap() {
        return classes;
    }

    public List<JarResource> resources() {
        return resources;
    }

    public KnownValueStore knownValues() {
        return knownValues;
    }

    public Map<String, byte[]> originalClassBytes() {
        return originalClassBytes;
    }

    public void markSafetyRestored(String owner) {
        safetyRestoredClasses.add(owner);
    }

    public boolean isSafetyRestored(String owner) {
        return safetyRestoredClasses.contains(owner);
    }

    public void markZkmArtifactField(String owner, String name, String desc) {
        zkmArtifactFields.add(owner + "." + name + ":" + desc);
        zkmArtifactFieldPatterns.add(name + ":" + desc);
    }

    public boolean isZkmArtifactField(String owner, String name, String desc) {
        return zkmArtifactFields.contains(owner + "." + name + ":" + desc);
    }

    public boolean matchesZkmArtifactFieldPattern(String name, String desc) {
        return zkmArtifactFieldPatterns.contains(name + ":" + desc);
    }

    public void markZkmArtifactMethod(String owner, MethodNode method) {
        zkmArtifactMethods.add(owner + "." + method.name + method.desc);
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof FieldInsnNode field
                    && (field.getOpcode() == Opcodes.GETSTATIC
                    || field.getOpcode() == Opcodes.PUTSTATIC)) {
                markZkmArtifactField(field.owner, field.name, field.desc);
            }
        }
    }

    public boolean isZkmArtifactMethod(String owner, String name, String desc) {
        return zkmArtifactMethods.contains(owner + "." + name + desc);
    }

    public void markGeneratedHelper(String owner, MethodNode method) {
        generatedHelpers.add(owner + "." + method.name + method.desc);
    }

    public boolean isGeneratedHelper(String owner, MethodNode method) {
        return generatedHelpers.contains(owner + "." + method.name + method.desc);
    }

    public void markGeneratedDesOwner(String owner) {
        generatedDesOwners.add(owner);
    }

    public boolean hasGeneratedDes(String owner) {
        return generatedDesOwners.contains(owner);
    }

    public void markMpcHelperClasses(Collection<String> classNames) {
        mpcHelperClasses.addAll(classNames);
    }

    public Set<String> mpcHelperClasses() {
        return Set.copyOf(mpcHelperClasses);
    }

    public void markMpcKeyField(String owner, String name, String desc) {
        mpcKeyFields.add(KnownValueStore.fieldKey(owner, name, desc));
        markZkmArtifactField(owner, name, desc);
    }

    public boolean isMpcKeyField(String owner, String name, String desc) {
        return mpcKeyFields.contains(KnownValueStore.fieldKey(owner, name, desc));
    }

    public boolean recordControlField(String fieldKey, Object value) {
        return controlFields.putIfAbsent(fieldKey, value) == null;
    }

    public Map<String, Object> controlFields() {
        return java.util.Collections.unmodifiableMap(controlFields);
    }

    public void markStaticPoolsRebuilt(String owner) {
        rebuiltStaticPoolClasses.add(owner);
    }

    public boolean areStaticPoolsRebuilt(String owner) {
        return rebuiltStaticPoolClasses.contains(owner);
    }

    public Optional<ClassNode> findClass(String internalName) {
        JarClass jarClass = classes.get(internalName);
        return jarClass == null ? Optional.empty() : Optional.of(jarClass.node());
    }

    public Optional<MethodNode> findMethod(String owner, String name, String desc) {
        JarClass jarClass = classes.get(owner);
        if (jarClass == null) {
            return Optional.empty();
        }
        for (MethodNode method : jarClass.node().methods) {
            if (method.name.equals(name) && method.desc.equals(desc)) {
                return Optional.of(method);
            }
        }
        return Optional.empty();
    }

    public boolean isClassExcluded(JarClass jarClass) {
        return isClassExcluded(jarClass.node());
    }

    public boolean isClassExcluded(ClassNode owner) {
        return !options.excludes.isEmpty() && options.excludes.matchesClass(owner);
    }

    public boolean isClassExcluded(String owner) {
        return !options.excludes.isEmpty() && options.excludes.matchesClass(owner);
    }

    public boolean isMethodExcluded(ClassNode owner, MethodNode method) {
        return !options.excludes.isEmpty()
                && (options.excludes.matchesClass(owner) || options.excludes.matchesMethod(owner, method));
    }

    public boolean isMethodExcluded(String owner, String name, String desc) {
        return !options.excludes.isEmpty()
                && (options.excludes.matchesClass(owner) || options.excludes.matchesMethod(owner, name, desc));
    }

    public boolean isFieldExcluded(ClassNode owner, FieldNode field) {
        return !options.excludes.isEmpty()
                && (options.excludes.matchesClass(owner) || options.excludes.matchesField(owner, field));
    }

    public boolean isFieldExcluded(String owner, String name, String desc) {
        return !options.excludes.isEmpty()
                && (options.excludes.matchesClass(owner) || options.excludes.matchesField(owner, name, desc));
    }

    public void note(String note) {
        notes.add(note);
    }

    public List<String> notes() {
        return notes;
    }

    public static Map<String, JarClass> newClassMap() {
        return new LinkedHashMap<>();
    }
}
