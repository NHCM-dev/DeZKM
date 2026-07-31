package dev.nhcm.transforms;

import dev.nhcm.core.TransformContext;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.ClassNode;

import java.util.Optional;

import static org.junit.jupiter.api.Assertions.assertEquals;

class InvokeDynamicReferenceTransformerTest implements Opcodes {
    @Test
    void resolvesInterfaceKindFromInputAndRuntimeClasses() {
        ClassNode inputInterface = type("test/InputInterface", ACC_PUBLIC | ACC_INTERFACE | ACC_ABSTRACT);
        ClassNode inputClass = type("test/InputClass", ACC_PUBLIC);
        TransformContext context = TransformerTestSupport.context(inputInterface, inputClass);

        assertEquals(Optional.of(true),
                InvokeDynamicReferenceTransformer.interfaceStatus(context, inputInterface.name));
        assertEquals(Optional.of(false),
                InvokeDynamicReferenceTransformer.interfaceStatus(context, inputClass.name));
        assertEquals(Optional.of(true),
                InvokeDynamicReferenceTransformer.interfaceStatus(context, "java/util/List"));
        assertEquals(Optional.of(false),
                InvokeDynamicReferenceTransformer.interfaceStatus(context, "java/lang/String"));
        assertEquals(Optional.empty(),
                InvokeDynamicReferenceTransformer.interfaceStatus(context, "missing/dependency/Type"));
    }

    private static ClassNode type(String name, int access) {
        ClassNode node = new ClassNode();
        node.version = V1_8;
        node.access = access;
        node.name = name;
        node.superName = "java/lang/Object";
        return node;
    }
}
