package dev.nhcm.analysis;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.util.AsmHelper;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Handle;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.FieldNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

public final class DeobfuscationAudit implements Opcodes {
    private DeobfuscationAudit() {
    }

    public static Snapshot capture(TransformContext context) {
        int fields = 0;
        int methods = 0;
        int instructions = 0;
        int tryCatchBlocks = 0;
        int constantFields = 0;
        int clinitDecryptCalls = 0;
        int suspiciousClinitStrings = 0;
        int stringDecryptCalls = 0;
        int primitiveDecryptCalls = 0;
        int staticArrayLoads = 0;
        int invokeDynamic = 0;
        int lambdaInvokeDynamic = 0;
        int concatInvokeDynamic = 0;
        int zkmReferenceInvokeDynamic = 0;
        int otherInvokeDynamic = 0;
        int legacySubroutines = 0;
        int classSignatures = 0;
        int enumClasses = 0;
        int enumFields = 0;
        Set<String> lambdaHelpers = new HashSet<>();
        Set<String> syntheticLambdaHelpers = new HashSet<>();

        for (JarClass jarClass : context.classes()) {
            if (jarClass.node().signature != null) {
                classSignatures++;
            }
            if ((jarClass.node().access & ACC_ENUM) != 0) {
                enumClasses++;
            }
            fields += jarClass.node().fields.size();
            for (FieldNode field : jarClass.node().fields) {
                if (field.value != null) {
                    constantFields++;
                }
                if ((field.access & ACC_ENUM) != 0) {
                    enumFields++;
                }
            }
            methods += jarClass.node().methods.size();
            for (MethodNode method : jarClass.node().methods) {
                instructions += AsmHelper.realInstructions(method).size();
                if (method.tryCatchBlocks != null) {
                    tryCatchBlocks += method.tryCatchBlocks.size();
                }
                boolean clinit = method.name.equals("<clinit>");
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    int opcode = insn.getOpcode();
                    if (opcode == JSR || opcode == RET) {
                        legacySubroutines++;
                    }
                    if (insn instanceof InvokeDynamicInsnNode indy) {
                        invokeDynamic++;
                        if (isBootstrap(indy, "java/lang/invoke/LambdaMetafactory")) {
                            lambdaInvokeDynamic++;
                            countLambdaHelper(context, indy, lambdaHelpers, syntheticLambdaHelpers);
                        } else if (isBootstrap(indy, "java/lang/invoke/StringConcatFactory")) {
                            concatInvokeDynamic++;
                        } else if (isZkmReferenceInvokeDynamic(jarClass.node().name, indy)) {
                            zkmReferenceInvokeDynamic++;
                        } else {
                            otherInvokeDynamic++;
                        }
                    }
                    if (insn instanceof MethodInsnNode call) {
                        if (clinit && isStaticDecryptCall(call)) {
                            clinitDecryptCalls++;
                        }
                        Type[] args = Type.getArgumentTypes(call.desc);
                        Type result = Type.getReturnType(call.desc);
                        if (call.getOpcode() == INVOKESTATIC && isIntLong(args)) {
                            if (result.getDescriptor().equals("Ljava/lang/String;")) {
                                stringDecryptCalls++;
                            } else if (isPrimitive(result)) {
                                primitiveDecryptCalls++;
                            }
                        }
                    }
                    if (clinit && insn instanceof LdcInsnNode ldc
                            && ldc.cst instanceof String value && isSuspiciousEncryptedLiteral(value)) {
                        suspiciousClinitStrings++;
                    }
                    if (opcode >= IALOAD && opcode <= SALOAD) {
                        AbstractInsnNode index = AsmHelper.previousReal(insn);
                        AbstractInsnNode array = AsmHelper.previousReal(index);
                        if (array instanceof FieldInsnNode field
                                && field.getOpcode() == GETSTATIC
                                && field.desc.startsWith("[")) {
                            staticArrayLoads++;
                        }
                    }
                }
            }
        }
        return new Snapshot(context.classes().size(), fields, methods, instructions, tryCatchBlocks,
                constantFields, clinitDecryptCalls, suspiciousClinitStrings, stringDecryptCalls,
                primitiveDecryptCalls, staticArrayLoads, invokeDynamic, lambdaInvokeDynamic,
                concatInvokeDynamic, zkmReferenceInvokeDynamic, otherInvokeDynamic, legacySubroutines,
                classSignatures, enumClasses, enumFields, lambdaHelpers.size(), syntheticLambdaHelpers.size());
    }

    private static void countLambdaHelper(TransformContext context,
                                          InvokeDynamicInsnNode indy,
                                          Set<String> helpers,
                                          Set<String> syntheticHelpers) {
        if (indy.bsmArgs.length < 2
                || !(indy.bsmArgs[1] instanceof Handle handle)
                || !handle.getName().startsWith("lambda$")) {
            return;
        }
        MethodNode target = context.findMethod(handle.getOwner(), handle.getName(), handle.getDesc()).orElse(null);
        if (target == null) {
            return;
        }
        String key = handle.getOwner() + "." + handle.getName() + handle.getDesc();
        helpers.add(key);
        if ((target.access & ACC_SYNTHETIC) != 0) {
            syntheticHelpers.add(key);
        }
    }

    public static List<String> topResidualClasses(TransformContext context, int limit) {
        List<Residual> residuals = new ArrayList<>();
        for (JarClass jarClass : context.classes()) {
            int clinitDecrypt = 0;
            int suspiciousStrings = 0;
            int primitiveCalls = 0;
            int arrayLoads = 0;
            int indy = 0;
            for (MethodNode method : jarClass.node().methods) {
                boolean clinit = method.name.equals("<clinit>");
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (insn instanceof InvokeDynamicInsnNode indyInsn
                            && isZkmReferenceInvokeDynamic(jarClass.node().name, indyInsn)) {
                        indy++;
                    }
                    if (insn instanceof MethodInsnNode call) {
                        if (clinit && isStaticDecryptCall(call)) {
                            clinitDecrypt++;
                        }
                        if (call.getOpcode() == INVOKESTATIC
                                && isIntLong(Type.getArgumentTypes(call.desc))
                                && isPrimitive(Type.getReturnType(call.desc))) {
                            primitiveCalls++;
                        }
                    }
                    if (clinit && insn instanceof LdcInsnNode ldc
                            && ldc.cst instanceof String value && isSuspiciousEncryptedLiteral(value)) {
                        suspiciousStrings++;
                    }
                    if (insn.getOpcode() >= IALOAD && insn.getOpcode() <= SALOAD) {
                        AbstractInsnNode index = AsmHelper.previousReal(insn);
                        AbstractInsnNode array = AsmHelper.previousReal(index);
                        if (array instanceof FieldInsnNode field
                                && field.getOpcode() == GETSTATIC && field.desc.startsWith("[")) {
                            arrayLoads++;
                        }
                    }
                }
            }
            Residual residual = new Residual(jarClass.node().name, clinitDecrypt, suspiciousStrings,
                    primitiveCalls, arrayLoads, indy);
            if (residual.score() > 0) {
                residuals.add(residual);
            }
        }
        residuals.sort(Comparator.comparingInt(Residual::score).reversed()
                .thenComparing(Residual::owner));
        List<String> result = new ArrayList<>();
        for (int i = 0; i < Math.min(limit, residuals.size()); i++) {
            Residual residual = residuals.get(i);
            result.add(residual.owner + " [clinitDecrypt=" + residual.clinitDecrypt
                    + ", suspiciousStrings=" + residual.suspiciousStrings
                    + ", primitiveCalls=" + residual.primitiveCalls
                    + ", staticArrayLoads=" + residual.arrayLoads
                    + ", ZKM-indy=" + residual.indy + "]");
        }
        return result;
    }

    private static boolean isStaticDecryptCall(MethodInsnNode call) {
        return call.owner.equals("java/lang/String") && call.name.equals("toCharArray")
                || call.owner.startsWith("javax/crypto/")
                || call.owner.equals("javax/crypto/Cipher");
    }

    private static boolean isBootstrap(InvokeDynamicInsnNode indy, String owner) {
        return indy.bsm != null && indy.bsm.getOwner().equals(owner);
    }

    private static boolean isZkmReferenceInvokeDynamic(String owner, InvokeDynamicInsnNode indy) {
        return indy.bsm != null
                && indy.bsm.getTag() == H_INVOKESTATIC
                && indy.bsm.getOwner().equals(owner)
                && indy.bsm.getDesc().equals("(Ljava/lang/invoke/MethodHandles$Lookup;Ljava/lang/String;"
                + "Ljava/lang/invoke/MethodType;)Ljava/lang/invoke/CallSite;");
    }

    private static boolean isIntLong(Type[] args) {
        return args.length == 2 && args[0].getSort() == Type.INT && args[1].getSort() == Type.LONG;
    }

    private static boolean isPrimitive(Type type) {
        return type.getSort() >= Type.BOOLEAN && type.getSort() <= Type.DOUBLE;
    }

    private static boolean isSuspiciousEncryptedLiteral(String value) {
        if (value.length() < 4) {
            return false;
        }
        int controls = 0;
        for (int i = 0; i < value.length(); i++) {
            char c = value.charAt(i);
            if (c < 32 && c != '\n' && c != '\r' && c != '\t') {
                controls++;
            }
        }
        return controls >= 2;
    }

    public record Snapshot(int classes,
                           int fields,
                           int methods,
                           int instructions,
                           int tryCatchBlocks,
                           int constantFields,
                           int clinitDecryptCalls,
                           int suspiciousClinitStrings,
                           int stringDecryptCalls,
                           int primitiveDecryptCalls,
                           int staticArrayLoads,
                           int invokeDynamic,
                           int lambdaInvokeDynamic,
                           int concatInvokeDynamic,
                           int zkmReferenceInvokeDynamic,
                           int otherInvokeDynamic,
                           int legacySubroutines,
                           int classSignatures,
                           int enumClasses,
                           int enumFields,
                           int lambdaHelpers,
                           int syntheticLambdaHelpers) {
        public String summary() {
            return "classes=" + classes
                    + ", methods=" + methods
                    + ", fields=" + fields
                    + ", instructions=" + instructions
                    + ", try/catch=" + tryCatchBlocks
                    + ", ConstantValue fields=" + constantFields
                    + ", <clinit> decrypt calls=" + clinitDecryptCalls
                    + ", suspicious <clinit> strings=" + suspiciousClinitStrings
                    + ", (int,long)->String calls=" + stringDecryptCalls
                    + ", (int,long)->primitive calls=" + primitiveDecryptCalls
                    + ", direct static array loads=" + staticArrayLoads
                    + ", invokedynamic=" + invokeDynamic
                    + " (lambda=" + lambdaInvokeDynamic
                    + ", concat=" + concatInvokeDynamic
                    + ", ZKM-reference=" + zkmReferenceInvokeDynamic
                    + ", other=" + otherInvokeDynamic + ")"
                    + ", JSR/RET=" + legacySubroutines
                    + ", metadata(signatures=" + classSignatures
                    + ", enumClasses=" + enumClasses
                    + ", enumFields=" + enumFields
                    + ", syntheticLambdaHelpers=" + syntheticLambdaHelpers + "/" + lambdaHelpers + ")";
        }
    }

    private record Residual(String owner,
                            int clinitDecrypt,
                            int suspiciousStrings,
                            int primitiveCalls,
                            int arrayLoads,
                            int indy) {
        int score() {
            return clinitDecrypt * 5 + suspiciousStrings * 3 + primitiveCalls * 4 + arrayLoads * 2 + indy;
        }
    }
}
