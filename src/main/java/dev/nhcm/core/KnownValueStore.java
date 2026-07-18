package dev.nhcm.core;

import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.Map;
import java.util.Optional;

public final class KnownValueStore {
    private final Map<String, Object> staticFields = new LinkedHashMap<>();

    public static String fieldKey(String owner, String name, String desc) {
        return owner + "." + name + ":" + desc;
    }

    public boolean putStatic(String owner, String name, String desc, Object value) {
        if (value == null) {
            return false;
        }
        String key = fieldKey(owner, name, desc);
        Object previous = staticFields.get(key);
        if (sameValue(previous, value)) {
            return false;
        }
        staticFields.put(key, value);
        return true;
    }

    public Optional<Object> getStatic(String owner, String name, String desc) {
        return Optional.ofNullable(staticFields.get(fieldKey(owner, name, desc)));
    }

    public Map<String, Object> staticFields() {
        return staticFields;
    }

    private static boolean sameValue(Object left, Object right) {
        if (left == right) {
            return true;
        }
        if (left == null || right == null) {
            return false;
        }
        if (left instanceof Object[] leftArray && right instanceof Object[] rightArray) {
            return Arrays.deepEquals(leftArray, rightArray);
        }
        if (left instanceof int[] leftArray && right instanceof int[] rightArray) {
            return Arrays.equals(leftArray, rightArray);
        }
        if (left instanceof long[] leftArray && right instanceof long[] rightArray) {
            return Arrays.equals(leftArray, rightArray);
        }
        if (left instanceof byte[] leftArray && right instanceof byte[] rightArray) {
            return Arrays.equals(leftArray, rightArray);
        }
        if (left instanceof short[] leftArray && right instanceof short[] rightArray) {
            return Arrays.equals(leftArray, rightArray);
        }
        if (left instanceof char[] leftArray && right instanceof char[] rightArray) {
            return Arrays.equals(leftArray, rightArray);
        }
        if (left instanceof boolean[] leftArray && right instanceof boolean[] rightArray) {
            return Arrays.equals(leftArray, rightArray);
        }
        if (left instanceof float[] leftArray && right instanceof float[] rightArray) {
            return Arrays.equals(leftArray, rightArray);
        }
        if (left instanceof double[] leftArray && right instanceof double[] rightArray) {
            return Arrays.equals(leftArray, rightArray);
        }
        return left.equals(right);
    }
}
