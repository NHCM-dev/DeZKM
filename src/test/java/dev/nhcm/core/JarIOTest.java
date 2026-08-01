package dev.nhcm.core;

import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

class JarIOTest {
    @Test
    void recognizesJarSignatureArtifactsWithoutRemovingNormalMetadata() {
        assertTrue(JarIO.isSignatureEntry("META-INF/CLIENT.SF"));
        assertTrue(JarIO.isSignatureEntry("meta-inf/client.rsa"));
        assertTrue(JarIO.isSignatureEntry("META-INF/SIG-CUSTOM"));

        assertFalse(JarIO.isSignatureEntry("META-INF/MANIFEST.MF"));
        assertFalse(JarIO.isSignatureEntry("META-INF/services/example.Service"));
        assertFalse(JarIO.isSignatureEntry("assets/client.sf"));
    }
}
