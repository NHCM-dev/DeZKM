# DeZKM

Zelix KlassMaster deobfuscation playground.

## Build

```powershell
.\gradlew.bat jar
```

The runnable fat jar is written to:

```text
build/libs/DeZKM-0.8.0.jar
```

## Usage

```powershell
java -jar build\libs\DeZKM-0.8.0.jar input.jar output.jar --no-execute --verbose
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
--closed-world  Use archive-wide references to simplify public ZKM sentinels
                and prune unused generated methods, pools, and MPC classes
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

- `zkm-long-mpc`: evaluates stateful ZKM long encryption and Method Parameter Changes helpers in a bounded interpreter with a fresh heap for each target hierarchy. Read-only numeric loops reuse results when all primitive and array inputs match.
- `static-field-inline`: propagates resolved static primitive and string fields.
- `known-array-inline`: replaces resolved static primitive/string array loads with the original constants at their use sites.
- `zkm-inline-fixpoint`: repeatedly runs local constant propagation, primitive constant folding, and ZKM primitive method-parameter inlining until the current layer stops changing.
- `local-constant-inline`: tracks primitive locals through common ZKM stack patterns, `dup`/`dup2`, branches, monitor blocks, and static-field constants.
- `constant-folder`: folds primitive constant arithmetic such as xor, shifts, casts, comparisons, negation, and simple long/int/float/double expressions.
- `zkm-method-params`: detects primitive ZKM key parameters whose observed callsites are stable constants, including interface dispatch into implementors, then inlines only reads before the parameter slot is overwritten.
- `zkm-strings`: restores inline XOR and DES string pools, legacy JSR XOR literals, partial enum-name pools with corroborating field mappings, local string-array stores, and constant decryptor calls.
- `zkm-numbers`: evaluates constant primitive decryptor invocations through the restricted interpreter, including booleans and all JVM primitive types.
- `zkm-enhanced-indy`: resolves DES string and primitive constants using operand-stack data flow. For split MPC keys, the pass can recover a key from consistent callsites in the archive when the key-packing prefix and argument sources are identifiable.
- `zkm-static-scalar-tail`: decodes the legacy ZKM static long state machine when its complete control-flow template and repeated key are proven.
- `zkm-static-primitive-arrays`: evaluates only side-effect-free ZKM DES initializers that call a strict JDK crypto/string whitelist and write this class's `static final` primitive arrays, then emits compact literal assignments.
- `zkm-control-fields`: proves static guard values from their initialization and writes, including values assigned through simple setters.
- `zkm-flow`: folds proven comparisons and switch keys from operand-stack frames and redirects jumps that only lead to other jumps. When an operand can have side effects, its original evaluation remains in the output.
- `zkm-guard-split`: separates repeated null checks of a captured static reference into two paths. Tests of each known path are removed. A LambdaMetafactory site reached from both paths remains shared.
- `zkm-sentinel-cleanup`: in closed-world mode, removes self-guarded initializers that can only observe the JVM default, unused sentinel accessors, and discarded sentinel reads that cannot trigger application initialization.
- `zkm-trap-cleanup`: removes identity rethrow handlers, including helpers with widened access, after checking ordered handler dispatch. It also removes protected regions and handlers that have become unreachable.
- `zkm-invokedynamic`: reconstructs ZKM owner-local invokedynamic reference tables and replaces resolvable field/method reference callsites with direct bytecode instructions.
- `static-init-rebuild`: replaces fully resolved static decryptor initializers with direct constant field assignments.
- `zkm-static-tail-prune`: removes proven dead decrypt-pool prefixes while preserving real factories, fluent builders, enum construction, loop-filled arrays, and simple setter state.
- `zkm-metadata-repair`: restores enum constant/value-field flags, LambdaMetafactory helper flags, bridge flags, enum signatures, and bridge-proven generic interface arguments.
- `dead-zkm-artifacts`: removes now-unreferenced private static helper methods/fields and dead stores left behind by successful inlining.
- `zkm-des-initializer-prune`: in closed-world mode, removes dead DES pool work or evaluates it with a bounded interpreter and emits checked static assignments. Generated byte-array decoders are pruned when their references disappear.
- `zkm-mpc-helper-prune`: in closed-world mode, removes evaluated MPC helper classes once references from retained classes and resources have been checked.
- `peephole-cleanup`: removes small stack and branch leftovers that confuse decompilers.
- `bytecode-validation`: validates every transformed class at the end and restores its original bytes if the result is invalid. Aggressive static-tail edits also validate and roll back transactionally per class.

## Notes

Use `--no-execute` to keep the MPC interpreter and the other static passes active while disabling the MPC JVM fallback and JVM-based static-array evaluation. The MPC interpreter models helper objects, arrays, and selected collection operations in memory. Unsupported operations or exhausted budgets leave their initializer unresolved in this mode.

Use `--closed-world` for analysis artifacts when the input archive contains the callers and resources that use the generated ZKM members. This mode can remove members widened to public by an obfuscator. External callers and dynamically constructed reflection targets can depend on those members.

DeZKM does not guess values initialized by native code or genuinely runtime-derived keys. Those residuals are reported in the audit instead. JVM `ConstantValue` attributes support scalar primitives and strings only; object and array field initializers remain in a compact `<clinit>`, though decompilers such as CFR can render them at the field declaration.

The audit classifies invokedynamic callsites as LambdaMetafactory, StringConcatFactory, owner-local ZKM references, or other sites. Standard lambdas are preserved as lambdas; only their stripped compiler metadata is repaired.

Some `methodParameterChanges=random` invokedynamic sites can remain dynamic when the key is genuinely runtime-derived, for example event payload dispatch or lambda state that never appears as a stable primitive constant in the jar.
