# DeZKM

Zelix KlassMaster deobfuscation playground focused on ZKM 21+ style jars.

## Build

```powershell
.\gradlew.bat jar
```

The runnable fat jar is written to:

```text
build/libs/DeZKM-0.3.0.jar
```

## Usage

```powershell
java -jar build\libs\DeZKM-0.3.0.jar input.jar output.jar --verbose
```

If `output.jar` is omitted, DeZKM writes `<input>-dezkm.jar` next to the input jar.
Output jars are first written to a temporary file and replace the target only after a successful write.

Options:

```text
--no-execute   Do not execute isolated ZKM long decrypter classes
--no-flow      Skip ZKM flow cleanup
--no-strings   Skip string decryption
--no-numbers   Skip extra number simplification passes
--no-indy      Skip invokedynamic reference report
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
- `zkm-strings`: restores inline XOR string pools, DES-backed ZKM string pools, local string-array static field stores, and constant string decryptor calls.
- `zkm-numbers`: evaluates constant primitive decryptor invocations through the restricted interpreter.
- `zkm-flow`: removes common ZKM long-compare and fake local-variable jump flow noise, based on the public zkm-flow write-up pattern family.
- `zkm-trap-cleanup`: removes useless ZKM exception trap try/catch blocks and unreachable handler islands.
- `zkm-invokedynamic`: reconstructs ZKM owner-local invokedynamic reference tables and replaces resolvable field/method reference callsites with direct bytecode instructions.
- `static-init-rebuild`: replaces fully resolved static decryptor initializers with direct constant field assignments.
- `dead-zkm-artifacts`: removes now-unreferenced private static helper methods/fields and dead stores left behind by successful inlining.
- `peephole-cleanup`: removes small stack and branch leftovers that confuse decompilers.

## Notes

The interpreter is intentionally restricted: it evaluates string/array/primitive bytecode and selected JDK/crypto/string APIs, but it does not freely run arbitrary target code. Long MPC decrypters are loaded in an isolated class loader because ZKM's long scheme is stateful and otherwise painful to reproduce exactly.

Some `methodParameterChanges=random` invokedynamic sites can remain dynamic when the key is genuinely runtime-derived, for example event payload dispatch or lambda state that never appears as a stable primitive constant in the jar.
