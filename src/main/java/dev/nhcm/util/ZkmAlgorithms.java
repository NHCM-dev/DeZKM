package dev.nhcm.util;

import javax.crypto.Cipher;
import javax.crypto.SecretKeyFactory;
import javax.crypto.spec.DESKeySpec;
import javax.crypto.spec.IvParameterSpec;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.List;

public final class ZkmAlgorithms {
    private ZkmAlgorithms() {
    }

    public static List<String> splitStringPool(String encrypted, int firstLength) {
        List<String> result = new ArrayList<>();
        int cursor = 0;
        int length = firstLength;
        while (cursor >= 0 && cursor + length <= encrypted.length()) {
            result.add(encrypted.substring(cursor, cursor + length));
            cursor += length;
            if (cursor >= encrypted.length()) {
                break;
            }
            length = encrypted.charAt(cursor);
            cursor++;
        }
        return result;
    }

    public static String xorString(String input, int key1, int[] keyTable) {
        char[] chars = input.toCharArray();
        for (int i = 0; i < chars.length; i++) {
            chars[i] = (char) (chars[i] ^ keyTable[i % keyTable.length] ^ key1);
        }
        return new String(chars).intern();
    }

    public static String decryptDesString(String encrypted, long key, String transformation) throws Exception {
        byte[] encryptedBytes = encrypted.getBytes("ISO-8859-1");
        byte[] decrypted = des(key, transformation).doFinal(encryptedBytes);
        return zkmUtf(decrypted).intern();
    }

    public static byte[] decryptDesBytes(byte[] encrypted, long key, String transformation) throws Exception {
        return des(key, transformation).doFinal(encrypted);
    }

    public static Cipher des(long key, String transformation) throws Exception {
        Cipher cipher = Cipher.getInstance(transformation);
        SecretKeyFactory factory = SecretKeyFactory.getInstance("DES");
        cipher.init(Cipher.DECRYPT_MODE,
                factory.generateSecret(new DESKeySpec(longToBytes(key))),
                new IvParameterSpec(new byte[8]));
        return cipher;
    }

    public static byte[] longToBytes(long value) {
        byte[] bytes = new byte[8];
        for (int i = 0; i < 8; i++) {
            bytes[i] = (byte) (value << (i * 8) >>> 56);
        }
        return bytes;
    }

    public static long bytesToLong(byte[] bytes, int offset) {
        return ((long) bytes[offset] & 255L) << 56
                | ((long) bytes[offset + 1] & 255L) << 48
                | ((long) bytes[offset + 2] & 255L) << 40
                | ((long) bytes[offset + 3] & 255L) << 32
                | ((long) bytes[offset + 4] & 255L) << 24
                | ((long) bytes[offset + 5] & 255L) << 16
                | ((long) bytes[offset + 6] & 255L) << 8
                | ((long) bytes[offset + 7] & 255L);
    }

    public static String zkmUtf(byte[] input) {
        int out = 0;
        int len = input.length;
        char[] chars = new char[len];
        for (int i = 0; i < len; i++) {
            int value = input[i] & 255;
            if (value < 192) {
                chars[out++] = (char) value;
            } else if (value < 224) {
                if (i + 1 >= len) {
                    break;
                }
                int c = (value & 31) << 6;
                value = input[++i];
                c |= value & 63;
                chars[out++] = (char) c;
            } else if (i < len - 2) {
                int c = (value & 15) << 12;
                value = input[++i];
                c |= (value & 63) << 6;
                value = input[++i];
                c |= value & 63;
                chars[out++] = (char) c;
            }
        }
        return new String(chars, 0, out);
    }

    public static byte[] isoBytes(String value) {
        return value.getBytes(StandardCharsets.ISO_8859_1);
    }
}
