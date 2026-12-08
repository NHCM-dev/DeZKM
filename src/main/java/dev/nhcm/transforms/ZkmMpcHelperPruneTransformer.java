package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.JarResource;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import org.objectweb.asm.commons.ClassRemapper;
import org.objectweb.asm.commons.Remapper;
import org.objectweb.asm.tree.ClassNode;

import java.nio.charset.StandardCharsets;
import java.util.ArrayDeque;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

/** Removes evaluated MPC helper components whose types have no remaining external references. */
public final class ZkmMpcHelperPruneTransformer implements Transformer {
    @Override
    public String name() {
        return "zkm-mpc-helper-prune";
    }

    @Override
    public int transform(TransformContext context) {
        if (!context.options().closedWorld) {
            return 0;
        }
        Set<String> candidates = new TreeSet<>();
        for (String name : context.mpcHelperClasses()) {
            ClassNode owner = context.findClass(name).orElse(null);
            if (owner != null && !context.isClassExcluded(owner)
                    && owner.methods.stream().noneMatch(method -> context.isMethodExcluded(owner, method))
                    && owner.fields.stream().noneMatch(field -> context.isFieldExcluded(owner, field))
                    && !context.isSafetyRestored(name)) {
                candidates.add(name);
            }
        }
        if (candidates.isEmpty()) {
            return 0;
        }

        Set<String> live = new LinkedHashSet<>();
        Map<String, Set<String>> dependencies = new HashMap<>();
        for (JarClass jarClass : context.classes()) {
            ClassNode owner = jarClass.node();
            Set<String> references = collectReferences(owner, candidates);
            if (candidates.contains(owner.name)) {
                dependencies.put(owner.name, references);
            } else {
                live.addAll(references);
            }
        }
        for (JarResource resource : context.resources()) {
            String content = new String(resource.bytes(), StandardCharsets.UTF_8);
            for (String candidate : candidates) {
                String binaryName = candidate.replace('/', '.');
                if (resource.entryName().contains(candidate) || resource.entryName().contains(binaryName)
                        || content.contains(candidate) || content.contains(binaryName)) {
                    live.add(candidate);
                }
            }
        }
        ArrayDeque<String> pending = new ArrayDeque<>(live);
        while (!pending.isEmpty()) {
            for (String dependency : dependencies.getOrDefault(pending.removeFirst(), Set.of())) {
                if (live.add(dependency)) {
                    pending.add(dependency);
                }
            }
        }
        candidates.removeAll(live);
        candidates.forEach(context.classMap()::remove);
        if (!candidates.isEmpty()) {
            context.note("Removed unreferenced MPC helper classes: " + String.join(", ", candidates));
        }
        return candidates.size();
    }

    private static Set<String> collectReferences(ClassNode owner, Set<String> candidates) {
        Set<String> references = new LinkedHashSet<>();
        owner.accept(new ClassRemapper(new ClassNode(), new Remapper() {
            @Override
            public String map(String internalName) {
                if (candidates.contains(internalName)) {
                    references.add(internalName);
                }
                return internalName;
            }

            @Override
            public Object mapValue(Object value) {
                if (value instanceof String text) {
                    String internalName = text.replace('.', '/');
                    if (candidates.contains(internalName)) {
                        references.add(internalName);
                    }
                }
                return super.mapValue(value);
            }
        }));
        references.remove(owner.name);
        return references;
    }
}
