# Give both JITs one package beside the checker and AOT

Move the two implementations, their tests and their Agda models to
[`agda-oxide/jit/`](../../agda-oxide/jit/README.md). This supersedes
the [earlier placement](1391_runtime_jit_location.md). Both compilers
consume the semantics libraries. Keeping the package beside `aot/`
makes this dependency direction visible. Keep the installed family
selector and general reductions in the ordinary evaluator.

## Migrate callers

| Previous Dune library | Current Dune library | Previous module | Current module |
| --- | --- | --- | --- |
| `agx-semantics.eval_jit` | `agx-jit.eval` | `Eval_jit` | `Eval_jit` |
| `agx-jit` | `agx-jit.runtime` | `Jit` | `Runtime_jit` |
| `agx-jit.natural` | `agx-jit.runtime.natural` | `Nat_jit` | `Nat_jit` |
| `agx-jit.erased` | `agx-jit.runtime.erased` | `Nat_erased` | `Nat_erased` |

Use the new names directly. There are no forwarding libraries. The
unqualified package name now covers both consumers. Rename the scalar
Agda module from `jit` to `runtime_jit` along with its implementation.
Keep the CLI flags and object ABI unchanged. Links to current sources
follow the move. Experiments that patch a pinned archive retain that
revision's paths and dependency names.

Keep four library targets. EvalJIT needs evaluator operations and
terms. The scalar runtime needs checked entries and scalar admission.
Only the natural compiler links the Cranelift bridge directly. The
erased front end supplies its plan. Neither the semantic checker nor
the scalar implementation acquires a dependency on native code
generation through the move.

## Evidence and scope

The generated META lists the four libraries. The semantics install
manifest no longer contains EvalJIT. Three separate Dune executables
linked against the install tree and exercised a guarded hit and miss,
a Boolean selector, and portable and native unary batches. All 92
EvalJIT and 140 RuntimeJIT cases passed. On the same sample inputs,
the CLI returned the same closed, Boolean-indexed and natural results
as at `770f3b12`. The unary CLIF dump and object matched byte for byte.

The [two consumers](1390_jit_responsibilities.md) keep their existing
trust and cost policies. Whether a future operation can share a lower
level library depends on its input, validity and ownership contracts.
