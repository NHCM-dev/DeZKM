package dev.nhcm.util;

import org.objectweb.asm.Type;

public final class DescriptorHelper {
    private DescriptorHelper() {
    }

    public static Class<?> toJavaClass(Type type) {
        return switch (type.getSort()) {
            case Type.BOOLEAN -> boolean.class;
            case Type.CHAR -> char.class;
            case Type.BYTE -> byte.class;
            case Type.SHORT -> short.class;
            case Type.INT -> int.class;
            case Type.FLOAT -> float.class;
            case Type.LONG -> long.class;
            case Type.DOUBLE -> double.class;
            case Type.VOID -> void.class;
            case Type.ARRAY -> arrayClass(type);
            case Type.OBJECT -> objectClass(type);
            default -> Object.class;
        };
    }

    private static Class<?> arrayClass(Type type) {
        try {
            return Class.forName(type.getDescriptor().replace('/', '.'));
        } catch (ClassNotFoundException e) {
            return Object[].class;
        }
    }

    private static Class<?> objectClass(Type type) {
        String name = type.getClassName();
        return switch (name) {
            case "java.lang.String" -> String.class;
            case "java.lang.Object" -> Object.class;
            case "java.lang.Class" -> Class.class;
            case "java.lang.Integer" -> Integer.class;
            case "java.lang.Long" -> Long.class;
            case "java.lang.Boolean" -> Boolean.class;
            case "java.lang.Byte" -> Byte.class;
            case "java.lang.Character" -> Character.class;
            case "java.lang.Short" -> Short.class;
            case "java.lang.Float" -> Float.class;
            case "java.lang.Double" -> Double.class;
            default -> Object.class;
        };
    }
}
