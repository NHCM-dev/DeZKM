# DeZKM

Zelix KlassMaster deobfuscation playground focused on ZKM 21+ style jars.

## Build

```powershell
.\gradlew.bat jar
```

The runnable fat jar is written to:

```text
build/libs/DeZKM-0.6.0.jar
```

## Usage

```powershell
java -jar build\libs\DeZKM-0.6.0.jar input.jar output.jar --verbose
```

If `output.jar` is omitted, DeZKM writes `<input>-dezkm.jar` next to the input jar.
Output jars are first written to a temporary file and replace the target only after a successful write.

Options:

```text
--no-execute   Disable isolated JVM evaluation for ZKM MPC and pure static arrays
--no-flow      Skip ZKM flow cleanup
--no-strings   Skip string decryption
--no-numbers   Skip extra number simplification passes
--no-indy      Skip ZKM invokedynamic reference decryption
--verbose      Print extra diagnostics where available
--debug        Print debug logs and stack traces
--quiet        Print only warnings and errors to console
--continue-on-error
              Keep running later transformers after a transformer failure
--exclude <rule>
              Skip matching classes/methods/fields; repeatable
--exclude-file <path>
              Read UTF-8 exclude rules, one per line (# comments allowed)
--log-file <path>
              Write full logs to a UTF-8 text file
--version, -v Print version and exit
```

## Current Passes

- `zkm-long-mpc`: resolves stateful ZKM long encryption / Method Parameter Changes bootstrap patterns by initializing isolated original classes and invoking long decrypters with the detected lookup class/key shape.
- `static-field-inline`: propagates resolved static primitive and string fields.
- `known-array-inline`: replaces resolved static primitive/string array loads with the original constants at their use sites.
- `zkm-inline-fixpoint`: repeatedly runs local constant propagation, primitive constant folding, and ZKM primitive method-parameter inlining until the current layer stops changing.
- `local-constant-inline`: tracks primitive locals through common ZKM stack patterns, `dup`/`dup2`, branches, monitor blocks, and static-field constants.
- `constant-folder`: folds primitive constant arithmetic such as xor, shifts, casts, comparisons, negation, and simple long/int/float/double expressions.
- `zkm-method-params`: detects primitive ZKM key parameters whose observed callsites are stable constants, including interface dispatch into implementors, then inlines only reads before the parameter slot is overwritten.
- `zkm-strings`: restores inline XOR and DES string pools, legacy JSR XOR literals, partial enum-name pools with corroborating field mappings, local string-array stores, and constant decryptor calls.
- `zkm-numbers`: evaluates constant primitive decryptor invocations through the restricted interpreter, including booleans and all JVM primitive types.
- `zkm-static-scalar-tail`: decodes the legacy ZKM static long state machine when its complete control-flow template and repeated key are proven.
- `zkm-static-primitive-arrays`: evaluates only side-effect-free ZKM DES initializers that call a strict JDK crypto/string whitelist and write this class's `static final` primitive arrays, then emits compact literal assignments.
- `zkm-flow`: removes common ZKM guard flow and folds locally proven arithmetic comparisons and switch keys. Expressions containing field reads, calls, array access, monitor operations, or exception boundaries are rejected.
- `zkm-trap-cleanup`: removes useless ZKM exception trap try/catch blocks and unreachable handler islands.
- `zkm-invokedynamic`: reconstructs ZKM owner-local invokedynamic reference tables and replaces resolvable field/method reference callsites with direct bytecode instructions.
- `static-init-rebuild`: replaces fully resolved static decryptor initializers with direct constant field assignments.
- `zkm-static-tail-prune`: removes proven dead decrypt-pool prefixes while preserving real factories, fluent builders, enum construction, loop-filled arrays, and simple setter state.
- `zkm-metadata-repair`: restores enum constant/value-field flags, LambdaMetafactory helper flags, bridge flags, enum signatures, and bridge-proven generic interface arguments.
- `dead-zkm-artifacts`: removes now-unreferenced private static helper methods/fields and dead stores left behind by successful inlining.
- `peephole-cleanup`: removes small stack and branch leftovers that confuse decompilers.
- `bytecode-validation`: validates every transformed class at the end and restores its original bytes if the result is invalid. Aggressive static-tail edits also validate and roll back transactionally per class.

## Notes

The interpreter is intentionally restricted: it evaluates string/array/primitive bytecode and selected JDK/crypto/string APIs, but it does not freely run arbitrary target code. By default, the long MPC and pure static-array passes may load sanitized classes in isolated class loaders because those ZKM schemes are stateful. A class loader is not a security sandbox; use `--no-execute` for untrusted jars. Non-executing static interpreter passes still run with that option.

DeZKM does not guess values initialized by native code or genuinely runtime-derived keys. Those residuals are reported in the audit instead. JVM `ConstantValue` attributes support scalar primitives and strings only; object and array field initializers remain in a compact `<clinit>`, though decompilers such as CFR can render them at the field declaration.

The audit classifies invokedynamic callsites as LambdaMetafactory, StringConcatFactory, owner-local ZKM references, or other sites. Standard lambdas are preserved as lambdas; only their stripped compiler metadata is repaired.

Some `methodParameterChanges=random` invokedynamic sites can remain dynamic when the key is genuinely runtime-derived, for example event payload dispatch or lambda state that never appears as a stable primitive constant in the jar.
