package dev.nhcm.transforms;

import dev.nhcm.eval.ConstantInterpreter;
import org.junit.jupiter.api.Test;
import org.objectweb.asm.ClassReader;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.MethodNode;

import javax.crypto.Cipher;
import javax.crypto.SecretKeyFactory;
import javax.crypto.spec.DESKeySpec;
import javax.crypto.spec.IvParameterSpec;
import java.nio.charset.StandardCharsets;
import java.util.Map;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

class DesRegionEvaluationTest {
    @Test
    void materializesAnInternedStringAndDiscardsPartialResultsOnFailure() throws Exception {
        Cipher encrypt = Cipher.getInstance("DES/CBC/PKCS5Padding");
        encrypt.init(Cipher.ENCRYPT_MODE,
                SecretKeyFactory.getInstance("DES").generateSecret(new DESKeySpec(new byte[8])),
                new IvParameterSpec(new byte[8]));
        String ciphertext = new String(encrypt.doFinal("可读字符串".getBytes(StandardCharsets.UTF_8)),
                StandardCharsets.ISO_8859_1);
        ClassNode owner = new ClassNode();
        try (var stream = DesFixture.class.getResourceAsStream("DesRegionEvaluationTest$DesFixture.class")) {
            new ClassReader(stream).accept(owner, ClassReader.SKIP_FRAMES);
        }
        MethodNode fragment = owner.methods.stream().filter(method -> method.name.equals("decrypt"))
                .findFirst().orElseThrow();
        var context = TransformerTestSupport.context(owner);

        var result = ConstantInterpreter.evaluateDesRegion(context, owner, fragment,
                Map.of(), Map.of("ciphertext:Ljava/lang/String;", ciphertext), Set.of());
        assertEquals(Map.of("marker:J", 12L, "output:Ljava/lang/String;", "可读字符串"), result.orElseThrow());
        assertTrue(context.knownValues().staticFields().isEmpty());
        assertTrue(ConstantInterpreter.evaluateDesRegion(context, owner, fragment,
                Map.of(), Map.of("ciphertext:Ljava/lang/String;", "wrong"), Set.of()).isEmpty());
    }

    static final class DesFixture {
        static String ciphertext;
        static String output;
        static long marker;

        static void decrypt() throws Exception {
            marker = 12L;
            Cipher cipher = Cipher.getInstance("DES/CBC/PKCS5Padding");
            cipher.init(Cipher.DECRYPT_MODE,
                    SecretKeyFactory.getInstance("DES").generateSecret(new DESKeySpec(new byte[8])),
                    new IvParameterSpec(new byte[8]));
            output = new String(cipher.doFinal(ciphertext.getBytes("ISO-8859-1")), "UTF-8").intern();
        }
    }
}
