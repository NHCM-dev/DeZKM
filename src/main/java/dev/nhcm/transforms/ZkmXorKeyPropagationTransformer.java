package dev.nhcm.transforms;

import dev.nhcm.core.JarClass;
import dev.nhcm.core.TransformContext;
import dev.nhcm.core.Transformer;
import org.objectweb.asm.Opcodes;
import org.objectweb.asm.Type;
import org.objectweb.asm.tree.AbstractInsnNode;
import org.objectweb.asm.tree.FieldInsnNode;
import org.objectweb.asm.tree.IincInsnNode;
import org.objectweb.asm.tree.InvokeDynamicInsnNode;
import org.objectweb.asm.tree.LdcInsnNode;
import org.objectweb.asm.tree.MethodInsnNode;
import org.objectweb.asm.tree.MethodNode;
import org.objectweb.asm.tree.VarInsnNode;
import org.objectweb.asm.tree.analysis.Analyzer;
import org.objectweb.asm.tree.analysis.AnalyzerException;
import org.objectweb.asm.tree.analysis.BasicInterpreter;
import org.objectweb.asm.tree.analysis.BasicValue;
import org.objectweb.asm.tree.analysis.Frame;
import org.objectweb.asm.tree.analysis.Interpreter;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Optional;
import java.util.Set;

/**
 * Solves the XOR-affine long parameters introduced by ZKM method parameter
 * changes. Components without a consistent constant anchor are left untouched.
 */
public final class ZkmXorKeyPropagationTransformer implements Transformer, Opcodes {
    @Override
    public String name() {
        return "zkm-xor-key-propagation";
    }

    @Override
    public int transform(TransformContext context) {
        Map<MethodKey, MethodNode> methods = collectMethods(context);
        Map<ParamKey, Observation> observations = collectObservations(context, methods);
        Solution solution = solve(observations);

        int changes = 0;
        int changedMethods = 0;
        for (Map.Entry<ParamKey, Long> entry : solution.values.entrySet()) {
            ParamKey key = entry.getKey();
            MethodNode method = methods.get(key.method);
            if (method == null) {
                continue;
            }
            int methodChanges = inlineParameter(method, key.slot, entry.getValue());
            if (methodChanges > 0) {
                changes += methodChanges;
                changedMethods++;
            }
        }

        if (context.options().verbose && changes > 0) {
            context.note("ZKM XOR key propagation: inlined " + changes + " long loads across "
                    + changedMethods + " methods from " + solution.solvedComponents
                    + " anchored components; rejected " + solution.rejectedComponents
                    + " unanchored/conflicting components.");
        }
        return changes;
    }

    private static Map<MethodKey, MethodNode> collectMethods(TransformContext context) {
        Map<MethodKey, MethodNode> result = new LinkedHashMap<>();
        for (JarClass jarClass : context.classes()) {
            if (context.isClassExcluded(jarClass)) {
                continue;
            }
            for (MethodNode method : jarClass.node().methods) {
                if (!context.isMethodExcluded(jarClass.node(), method)) {
                    result.put(new MethodKey(jarClass.node().name, method.name, method.desc), method);
                }
            }
        }
        return result;
    }

    private static Map<ParamKey, Observation> collectObservations(TransformContext context,
                                                                  Map<MethodKey, MethodNode> methods) {
        Map<ParamKey, Observation> result = new LinkedHashMap<>();
        Map<MethodKey, Map<Integer, ParamKey>> parameters = new HashMap<>();
        for (Map.Entry<MethodKey, MethodNode> entry : methods.entrySet()) {
            Map<Integer, ParamKey> byArgument = longParameters(entry.getKey(), entry.getValue());
            parameters.put(entry.getKey(), byArgument);
            for (ParamKey key : byArgument.values()) {
                result.put(key, new Observation());
            }
        }

        for (Map.Entry<MethodKey, MethodNode> entry : methods.entrySet()) {
            MethodKey callerKey = entry.getKey();
            MethodNode caller = entry.getValue();
            Map<Integer, ParamKey> callerParameters = parameters.getOrDefault(callerKey, Map.of());
            Frame<XorValue>[] frames;
            try {
                frames = new Analyzer<>(new XorInterpreter(context, callerParameters))
                        .analyze(callerKey.owner, caller);
            } catch (AnalyzerException | RuntimeException ignored) {
                markCallsUnknown(caller, methods, parameters, result);
                continue;
            }

            AbstractInsnNode[] insns = caller.instructions.toArray();
            for (int index = 0; index < insns.length; index++) {
                AbstractInsnNode insn = insns[index];
                Frame<XorValue> frame = frames[index];
                if (insn instanceof MethodInsnNode call) {
                    MethodKey target = new MethodKey(call.owner, call.name, call.desc);
                    Map<Integer, ParamKey> targetParameters = parameters.get(target);
                    if (targetParameters == null || targetParameters.isEmpty()) {
                        continue;
                    }
                    observeCall(frame, Type.getArgumentTypes(call.desc), targetParameters, result);
                } else if (insn instanceof InvokeDynamicInsnNode indy && isEnhancedIndy(indy.desc)) {
                    XorExpression expression = argumentExpression(frame, Type.getArgumentTypes(indy.desc), 1);
                    if (expression != null && expression.parameter != null) {
                        Observation observation = result.get(expression.parameter);
                        if (observation != null) {
                            observation.keyUse = true;
                        }
                    }
                }
            }
        }
        return result;
    }

    private static void observeCall(Frame<XorValue> frame,
                                    Type[] arguments,
                                    Map<Integer, ParamKey> targetParameters,
                                    Map<ParamKey, Observation> observations) {
        for (Map.Entry<Integer, ParamKey> entry : targetParameters.entrySet()) {
            XorExpression expression = argumentExpression(frame, arguments, entry.getKey());
            Observation observation = observations.get(entry.getValue());
            if (observation == null) {
                continue;
            }
            if (expression == null) {
                observation.unknown = true;
            } else if (expression.parameter == null) {
                observation.anchors.add(expression.xor);
            } else {
                observation.edges.add(new Edge(expression.parameter, expression.xor));
            }
        }
    }

    private static XorExpression argumentExpression(Frame<XorValue> frame, Type[] arguments, int argumentIndex) {
        if (frame == null || argumentIndex < 0 || argumentIndex >= arguments.length) {
            return null;
        }
        int stackIndex = frame.getStackSize() - arguments.length + argumentIndex;
        if (stackIndex < 0 || stackIndex >= frame.getStackSize()) {
            return null;
        }
        XorValue value = frame.getStack(stackIndex);
        return value == null ? null : value.expression;
    }

    private static void markCallsUnknown(MethodNode caller,
                                         Map<MethodKey, MethodNode> methods,
                                         Map<MethodKey, Map<Integer, ParamKey>> parameters,
                                         Map<ParamKey, Observation> observations) {
        for (AbstractInsnNode insn : caller.instructions.toArray()) {
            if (!(insn instanceof MethodInsnNode call)) {
                continue;
            }
            MethodKey target = new MethodKey(call.owner, call.name, call.desc);
            if (!methods.containsKey(target)) {
                continue;
            }
            for (ParamKey key : parameters.getOrDefault(target, Map.of()).values()) {
                observations.get(key).unknown = true;
            }
        }
    }

    private static Solution solve(Map<ParamKey, Observation> observations) {
        Map<ParamKey, List<Edge>> graph = new LinkedHashMap<>();
        for (ParamKey key : observations.keySet()) {
            graph.put(key, new ArrayList<>());
        }
        for (Map.Entry<ParamKey, Observation> entry : observations.entrySet()) {
            for (Edge edge : entry.getValue().edges) {
                if (!graph.containsKey(edge.target)) {
                    entry.getValue().unknown = true;
                    continue;
                }
                graph.get(entry.getKey()).add(edge);
                graph.get(edge.target).add(new Edge(entry.getKey(), edge.xor));
            }
        }

        Map<ParamKey, Long> values = new LinkedHashMap<>();
        Set<ParamKey> visited = new HashSet<>();
        int solvedComponents = 0;
        int rejectedComponents = 0;
        for (ParamKey root : graph.keySet()) {
            if (!visited.add(root)) {
                continue;
            }
            Map<ParamKey, Long> relative = new LinkedHashMap<>();
            ArrayDeque<ParamKey> queue = new ArrayDeque<>();
            relative.put(root, 0L);
            queue.add(root);
            boolean conflict = false;
            boolean unknown = false;
            boolean keyUse = false;
            Long rootValue = null;

            while (!queue.isEmpty()) {
                ParamKey current = queue.removeFirst();
                Observation observation = observations.get(current);
                unknown |= observation.unknown;
                keyUse |= observation.keyUse;
                long currentRelative = relative.get(current);
                for (long anchor : observation.anchors) {
                    long candidateRoot = anchor ^ currentRelative;
                    if (rootValue == null) {
                        rootValue = candidateRoot;
                    } else if (rootValue.longValue() != candidateRoot) {
                        conflict = true;
                    }
                }
                for (Edge edge : graph.get(current)) {
                    long candidate = currentRelative ^ edge.xor;
                    Long previous = relative.putIfAbsent(edge.target, candidate);
                    if (previous == null) {
                        visited.add(edge.target);
                        queue.addLast(edge.target);
                    } else if (previous.longValue() != candidate) {
                        conflict = true;
                    }
                }
            }

            if (!conflict && !unknown && keyUse && rootValue != null) {
                for (Map.Entry<ParamKey, Long> entry : relative.entrySet()) {
                    values.put(entry.getKey(), rootValue ^ entry.getValue());
                }
                solvedComponents++;
            } else if (keyUse) {
                rejectedComponents++;
            }
        }
        return new Solution(values, solvedComponents, rejectedComponents);
    }

    private static int inlineParameter(MethodNode method, int slot, long value) {
        int changes = 0;
        for (AbstractInsnNode insn : method.instructions.toArray()) {
            if (insn instanceof VarInsnNode variable && variable.var == slot) {
                if (variable.getOpcode() == LLOAD) {
                    method.instructions.set(variable, new LdcInsnNode(value));
                    changes++;
                } else if (variable.getOpcode() == LSTORE
                        || variable.getOpcode() == ISTORE
                        || variable.getOpcode() == DSTORE
                        || variable.getOpcode() == FSTORE
                        || variable.getOpcode() == ASTORE) {
                    break;
                }
            } else if (insn instanceof IincInsnNode iinc && iinc.var == slot) {
                break;
            }
        }
        return changes;
    }

    private static Map<Integer, ParamKey> longParameters(MethodKey owner, MethodNode method) {
        Map<Integer, ParamKey> result = new LinkedHashMap<>();
        Type[] arguments = Type.getArgumentTypes(method.desc);
        int slot = (method.access & ACC_STATIC) == 0 ? 1 : 0;
        for (int index = 0; index < arguments.length; index++) {
            Type argument = arguments[index];
            if (argument.getSort() == Type.LONG) {
                result.put(index, new ParamKey(owner, index, slot));
            }
            slot += argument.getSize();
        }
        return result;
    }

    private static boolean isEnhancedIndy(String desc) {
        Type[] args = Type.getArgumentTypes(desc);
        return args.length == 2
                && args[0].getSort() == Type.INT
                && args[1].getSort() == Type.LONG;
    }

    private record MethodKey(String owner, String name, String desc) {
    }

    private record ParamKey(MethodKey method, int argument, int slot) {
    }

    private record Edge(ParamKey target, long xor) {
    }

    private record Solution(Map<ParamKey, Long> values, int solvedComponents, int rejectedComponents) {
    }

    private static final class Observation {
        final Set<Long> anchors = new LinkedHashSet<>();
        final Set<Edge> edges = new LinkedHashSet<>();
        boolean unknown;
        boolean keyUse;
    }

    private record XorExpression(ParamKey parameter, long xor) {
        static XorExpression constant(long value) {
            return new XorExpression(null, value);
        }

        static XorExpression parameter(ParamKey parameter) {
            return new XorExpression(parameter, 0L);
        }

        static XorExpression xor(XorExpression left, XorExpression right) {
            if (left == null || right == null) {
                return null;
            }
            if (left.parameter == null && right.parameter == null) {
                return constant(left.xor ^ right.xor);
            }
            if (left.parameter == null) {
                return new XorExpression(right.parameter, left.xor ^ right.xor);
            }
            if (right.parameter == null) {
                return new XorExpression(left.parameter, left.xor ^ right.xor);
            }
            if (left.parameter.equals(right.parameter)) {
                return constant(left.xor ^ right.xor);
            }
            return null;
        }
    }

    private static final class XorValue extends BasicValue {
        final XorExpression expression;

        XorValue(BasicValue basic, XorExpression expression) {
            super(basic == null ? null : basic.getType());
            this.expression = expression;
        }

        @Override
        public boolean equals(Object object) {
            return object instanceof XorValue other
                    && super.equals(other)
                    && Objects.equals(expression, other.expression);
        }

        @Override
        public int hashCode() {
            return 31 * super.hashCode() + Objects.hashCode(expression);
        }
    }

    private static final class XorInterpreter extends Interpreter<XorValue> {
        private final BasicInterpreter basic = new BasicInterpreter();
        private final TransformContext context;
        private final Map<Integer, ParamKey> parametersByLocal;

        XorInterpreter(TransformContext context, Map<Integer, ParamKey> parametersByArgument) {
            super(ASM9);
            this.context = context;
            this.parametersByLocal = new HashMap<>();
            for (ParamKey key : parametersByArgument.values()) {
                this.parametersByLocal.put(key.slot, key);
            }
        }

        @Override
        public XorValue newValue(Type type) {
            BasicValue value = basic.newValue(type);
            return value == null ? null : new XorValue(value, null);
        }

        @Override
        public XorValue newParameterValue(boolean isInstanceMethod, int local, Type type) {
            BasicValue value = basic.newValue(type);
            ParamKey parameter = parametersByLocal.get(local);
            return new XorValue(value, parameter == null ? null : XorExpression.parameter(parameter));
        }

        @Override
        public XorValue newOperation(AbstractInsnNode insn) throws AnalyzerException {
            BasicValue value = basic.newOperation(insn);
            XorExpression expression = null;
            if (insn instanceof LdcInsnNode ldc && ldc.cst instanceof Long number) {
                expression = XorExpression.constant(number);
            } else if (insn instanceof FieldInsnNode field && field.getOpcode() == GETSTATIC && field.desc.equals("J")) {
                Optional<Object> known = context.knownValues().getStatic(field.owner, field.name, field.desc);
                if (known.isPresent() && known.get() instanceof Long number) {
                    expression = XorExpression.constant(number);
                }
            }
            return new XorValue(value, expression);
        }

        @Override
        public XorValue copyOperation(AbstractInsnNode insn, XorValue value) {
            return value;
        }

        @Override
        public XorValue unaryOperation(AbstractInsnNode insn, XorValue value) throws AnalyzerException {
            BasicValue result = basic.unaryOperation(insn, value);
            return result == null ? null : new XorValue(result, null);
        }

        @Override
        public XorValue binaryOperation(AbstractInsnNode insn, XorValue left, XorValue right) throws AnalyzerException {
            BasicValue result = basic.binaryOperation(insn, left, right);
            XorExpression expression = insn.getOpcode() == LXOR
                    ? XorExpression.xor(left.expression, right.expression)
                    : null;
            return result == null ? null : new XorValue(result, expression);
        }

        @Override
        public XorValue ternaryOperation(AbstractInsnNode insn,
                                         XorValue value1,
                                         XorValue value2,
                                         XorValue value3) throws AnalyzerException {
            BasicValue result = basic.ternaryOperation(insn, value1, value2, value3);
            return result == null ? null : new XorValue(result, null);
        }

        @Override
        public XorValue naryOperation(AbstractInsnNode insn, List<? extends XorValue> values) throws AnalyzerException {
            BasicValue result = basic.naryOperation(insn, values);
            return result == null ? null : new XorValue(result, null);
        }

        @Override
        public void returnOperation(AbstractInsnNode insn, XorValue value, XorValue expected) throws AnalyzerException {
            basic.returnOperation(insn, value, expected);
        }

        @Override
        public XorValue merge(XorValue left, XorValue right) {
            BasicValue merged = basic.merge(left, right);
            XorExpression expression = Objects.equals(left.expression, right.expression) ? left.expression : null;
            return new XorValue(merged, expression);
        }
    }
}
