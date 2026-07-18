package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import dev.nhcm.eval.ConstantInterpreter;
import dev.nhcm.util.AsmHelper;
import dev.nhcm.util.ValueResolver;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.ClassNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.InsnList;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;

import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;

public final class ZkmNumberTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-numbers";
    }

    @Override
    public int transform(TransformContext context) {
        if (!context.options().decryptNumbers) {
            return 0;
        }

        int changes = interpretStaticInitializers(context);
        Map<String, CachedNumberMethod> cachedMethods = detectCachedNumberMethods(context);
        ConstantInterpreter interpreter = new ConstantInterpreter(context, 30_000);
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (context.isMethodExcluded(jarClass.node(), method)) {
                    continue;
                }
                for (AbstractInsnNode insn : method.instructions.toArray()) {
                    if (!(insn instanceof MethodInsnNode call) || call.getOpcode() != INVOKESTATIC) {
                        continue;
                    }
                    if (context.isMethodExcluded(call.owner, call.name, call.desc)) {
                        continue;
                    }
                    Type returnType = Type.getReturnType(call.desc);
                    if (!isPrimitiveOrBoxable(returnType)) {
                        continue;
                    }
                    Type[] args = Type.getArgumentTypes(call.desc);
                    ArgumentConstants constants = collectArgumentConstants(context, method, call, args);
                    if (constants == null) {
                        continue;
                    }

                    Object value = null;
                    CachedNumberMethod cached = cachedMethods.get(methodKey(call.owner, call.name, call.desc));
                    if (cached != null && constants.values.length == 2
                            && constants.values[0] instanceof Number first
                            && constants.values[1] instanceof Number key) {
                        value = cached.decrypt(context, first.intValue(), key.longValue());
                    }
                    if (value != null && canInline(value)) {
                        replaceCall(method, call, constants, value);
                        changes++;
                        continue;
                    }

                    Optional<MethodNode> target = context.findMethod(call.owner, call.name, call.desc);
                    if (target.isEmpty() || target.get().instructions.size() > 900) {
                        continue;
                    }

                    ConstantInterpreter.Result result = interpreter.executeMethod(
                            context.findClass(call.owner).orElse(jarClass.node()),
                            target.get(),
                            constants.values);
                    if (!result.completed || result.returnValue == null || !canInline(result.returnValue)) {
                        continue;
                    }

                    replaceCall(method, call, constants, result.returnValue);
                    changes++;
                }
            }
        }
        if (context.options().debug && changes > 0 && !cachedMethods.isEmpty()) {
            context.log().debug("zkm-numbers detected cached helpers: " + cachedMethods.size());
        }
        return changes;
    }

    private static int interpretStaticInitializers(TransformContext context) {
        int before = context.knownValues().staticFields().size();
        ConstantInterpreter interpreter = new ConstantInterpreter(context);
        for (JarClass jarClass : context.classes()) {
            if (!context.isClassExcluded(jarClass)) {
                interpreter.executeStaticInitializer(jarClass.node());
            }
        }
        return Math.max(0, context.knownValues().staticFields().size() - before);
    }

    private static Map<String, CachedNumberMethod> detectCachedNumberMethods(TransformContext context) {
        Map<String, CachedNumberMethod> result = new HashMap<>();
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            ClassNode owner = jarClass.node();
            for (MethodNode method : owner.methods) {
                if (context.isMethodExcluded(owner, method)) {
                    continue;
                }
                CachedNumberMethod cached = detectCachedNumberMethod(owner, method);
                if (cached != null) {
                    result.put(methodKey(owner.name, method), cached);
                }
            }
        }
        return result;
    }

    private static CachedNumberMethod detectCachedNumberMethod(ClassNode owner, MethodNode method) {
        Type returnType = Type.getReturnType(method.desc);
        Type[] args = Type.getArgumentTypes(method.desc);
        if ((method.access & ACC_STATIC) == 0
                || args.length != 2
                || args[0].getSort() != Type.INT
                || args[1].getSort() != Type.LONG
                || !isPrimitiveOrBoxable(returnType)) {
            return null;
        }

        List<AbstractInsnNode> insns = AsmHelper.realInstructions(method);
        Integer seed = null;
        for (int i = 0; i + 1 < insns.size(); i++) {
            if (insns.get(i).getOpcode() != IXOR || !(insns.get(i + 1) instanceof VarInsnNode store) || store.getOpcode() != ISTORE) {
                continue;
            }
            Optional<Integer> value = AsmHelper.intValue(i > 0 ? insns.get(i - 1) : null);
            if (value.isPresent() && hasIndexMaskPrefix(insns, i)) {
                seed = value.get();
                break;
            }
        }
        if (seed == null) {
            return null;
        }

        FieldInsnNode pool = null;
        for (int i = 0; i + 2 < insns.size(); i++) {
            if (insns.get(i) instanceof FieldInsnNode field
                    && field.getOpcode() == GETSTATIC
                    && field.desc.equals("[J")
                    && insns.get(i + 2).getOpcode() == LALOAD) {
                pool = field;
                break;
            }
        }
        if (pool == null) {
            return null;
        }

        NumberMode mode = NumberMode.NORMAL;
        for (AbstractInsnNode insn : insns) {
            if (insn instanceof MethodInsnNode call) {
                if (call.owner.equals("java/lang/Float") && call.name.equals("intBitsToFloat") && call.desc.equals("(I)F")) {
                    mode = NumberMode.FLOAT_BITS;
                } else if (call.owner.equals("java/lang/Double") && call.name.equals("longBitsToDouble") && call.desc.equals("(J)D")) {
                    mode = NumberMode.DOUBLE_BITS;
                }
            }
        }
        return new CachedNumberMethod(pool.owner, pool.name, pool.desc, seed, returnType, mode);
    }

    private static boolean hasIndexMaskPrefix(List<AbstractInsnNode> insns, int ixorIndex) {
        int start = Math.max(0, ixorIndex - 8);
        boolean iload0 = false;
        boolean lload1 = false;
        boolean mask = false;
        boolean land = false;
        boolean l2i = false;
        boolean firstXor = false;
        for (int i = start; i < ixorIndex; i++) {
            AbstractInsnNode insn = insns.get(i);
            if (insn instanceof VarInsnNode var) {
                if (var.getOpcode() == ILOAD && var.var == 0) {
                    iload0 = true;
                } else if (var.getOpcode() == LLOAD && var.var == 1) {
                    lload1 = true;
                }
            }
            if (AsmHelper.longValue(insn).filter(value -> value == 32767L).isPresent()) {
                mask = true;
            }
            if (insn.getOpcode() == LAND) {
                land = true;
            } else if (insn.getOpcode() == L2I) {
                l2i = true;
            } else if (insn.getOpcode() == IXOR) {
                firstXor = true;
            }
        }
        return iload0 && lload1 && mask && land && l2i && firstXor;
    }

    private static void replaceCall(MethodNode method, MethodInsnNode call, ArgumentConstants constants, Object value) {
        AbstractInsnNode first = constants.firstInsn == null ? call : constants.firstInsn;
        InsnList replacement = new InsnList();
        replacement.add(AsmHelper.pushConstant(value));
        method.instructions.insertBefore(first, replacement);
        AsmHelper.removeInclusive(method.instructions, first, call);
    }

    private static ArgumentConstants collectArgumentConstants(TransformContext context, MethodNode method, MethodInsnNode call, Type[] args) {
        ValueResolver.Arguments arguments = ValueResolver.collectArguments(context, method, call, args);
        return arguments == null ? null : new ArgumentConstants(arguments.firstInsn(), arguments.values());
    }

    private static boolean isPrimitiveOrBoxable(Type type) {
        return switch (type.getSort()) {
            case Type.BOOLEAN, Type.BYTE, Type.CHAR, Type.SHORT, Type.INT, Type.LONG, Type.FLOAT, Type.DOUBLE -> true;
            default -> false;
        };
    }

    private static boolean canInline(Object value) {
        return value instanceof Integer
                || value instanceof Long
                || value instanceof Float
                || value instanceof Double
                || value instanceof Boolean
                || value instanceof Byte
                || value instanceof Short
                || value instanceof Character;
    }

    private static String methodKey(String owner, MethodNode method) {
        return methodKey(owner, method.name, method.desc);
    }

    private static String methodKey(String owner, String name, String desc) {
        return owner + "." + name + desc;
    }

    private static final class ArgumentConstants {
        final AbstractInsnNode firstInsn;
        final Object[] values;

        ArgumentConstants(AbstractInsnNode firstInsn, Object[] values) {
            this.firstInsn = firstInsn;
            this.values = values;
        }
    }

    private enum NumberMode {
        NORMAL,
        FLOAT_BITS,
        DOUBLE_BITS
    }

    private record CachedNumberMethod(String arrayOwner,
                                      String arrayName,
                                      String arrayDesc,
                                      int indexXor,
                                      Type returnType,
                                      NumberMode mode) {
        Object decrypt(TransformContext context, int first, long key) {
            Optional<Object> known = context.knownValues().getStatic(arrayOwner, arrayName, arrayDesc);
            if (known.isEmpty() || !(known.get() instanceof long[] pool)) {
                return null;
            }
            int index = first ^ (int) (key & 32767L) ^ indexXor;
            if (index < 0 || index >= pool.length) {
                return null;
            }
            long raw = pool[index] ^ key;
            return switch (returnType.getSort()) {
                case Type.BOOLEAN -> ((int) raw) != 0 ? 1 : 0;
                case Type.BYTE -> (int) (byte) raw;
                case Type.CHAR -> (int) (char) raw;
                case Type.SHORT -> (int) (short) raw;
                case Type.INT -> (int) raw;
                case Type.LONG -> raw;
                case Type.FLOAT -> mode == NumberMode.FLOAT_BITS
                        ? Float.intBitsToFloat((int) raw)
                        : (float) raw;
                case Type.DOUBLE -> mode == NumberMode.DOUBLE_BITS
                        ? Double.longBitsToDouble(raw)
                        : (double) raw;
                default -> null;
            };
        }
    }
}
