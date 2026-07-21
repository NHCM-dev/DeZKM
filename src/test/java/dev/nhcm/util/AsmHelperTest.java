package dev.nhcm.util;

import org.junit.jupiter.api.Test;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.InsnNode;
import org.objectweb.asm.tree.JumpInsnNode;
import org.objectweb.asm.tree.LabelNode;

import static org.junit.jupiter.api.Assertions.assertSame;
import static org.junit.jupiter.api.Assertions.assertTrue;

class AsmHelperTest implements Opcodes {
    @Test
    void rangeRemovalKeepsExternallyReferencedLabels() {
        InsnList instructions = new InsnList();
        LabelNode target = new LabelNode();
        JumpInsnNode jump = new JumpInsnNode(GOTO, target);
        InsnNode first = new InsnNode(ICONST_0);
        InsnNode last = new InsnNode(POP);
        instructions.add(jump);
        instructions.add(first);
        instructions.add(target);
        instructions.add(last);
        instructions.add(new InsnNode(RETURN));

        AsmHelper.removeInclusive(instructions, first, last);

        assertTrue(instructions.indexOf(target) >= 0);
        assertSame(target, jump.label);
    }
}
