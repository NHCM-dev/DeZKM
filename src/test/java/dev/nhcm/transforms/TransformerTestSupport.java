package dev.nhcm.transforms;

import dev.nhcm.core.DeZKMLog;
import dev.nhcm.core.JarClass;
import dev.nhcm.core.Options;
import dev.nhcm.core.TransformContext;
import org.objectweb.asm.ClassWriter;
import org.objectweb.asm.tree.ClassNode;

import java.nio.file.Path;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

final class TransformerTestSupport {
    private TransformerTestSupport() {
    }

    static TransformContext context(ClassNode... classes) {
        Map<String, JarClass> jars = new LinkedHashMap<>();
        Map<String, byte[]> originals = new LinkedHashMap<>();
        for (ClassNode node : classes) {
            jars.put(node.name, new JarClass(node.name + ".class", node));
            ClassWriter writer = new ClassWriter(0);
            node.accept(writer);
            originals.put(node.name, writer.toByteArray());
        }
        return new TransformContext(Path.of("input.jar"), Path.of("output.jar"), Options.defaults(),
                DeZKMLog.NOOP, jars, List.of(), originals);
    }
}
