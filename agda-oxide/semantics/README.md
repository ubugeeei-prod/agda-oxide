# Shared semantic infrastructure

Own resolution, elaboration, checking, checked terms, and semantic queries here.
Checking and proof assistance use the same type checker. Formatting and linting
may query semantic information without depending on native compilation. Language
server requests retain the same source origins and snapshot ownership as other
services. Native lowering consumes checked terms after these stages succeed.

| Component | Responsibility | Public library |
| --- | --- | --- |
| [`core`](core/README.md) | Terms, values, case trees, levels, conversion, and metavariables | `agx-semantics.core` |
| [`jit/eval`](jit/eval/README.md) | EvalJIT experiments for observed checker operations | `agx-semantics.eval_jit` |
| [`jit/runtime`](jit/runtime/README.md) | RuntimeJIT and portable execution of checked entries | `agx-jit`, `agx-jit.natural`, `agx-jit.erased` |
| [`scope`](scope/README.md) | Namespaces with fixities and the operators in scope | `agx-semantics.scope` |
| [`library`](library/README.md) | Embedded sources of the builtin modules | `agx-semantics.library` |
| [`elab`](elab/README.md) | Implicit arguments, case trees, with/rewrite, positivity, and termination | `agx-semantics.elab` |
| [`navigation`](navigation/README.md) | Resolved name occurrences of a checked source for hover and go to definition | `agx-semantics.navigation` |
| [`check`](check/README.md) | Scanning, parsing, and elaborating a source with its imports | `agx-semantics.check` |
| [`dump`](dump/README.md) | The human-readable checked HIR dump | `agx-semantics.dump` |

The [two JITs](../README.md#evaljit-and-runtimejit) share a source directory.
RuntimeJIT keeps its own Dune package so the checker can build independently
of the native program backend.

Keep specifications and tests beside each implementation. A checked mathematical
model does not establish executable refinement; document the current proof
boundary and unsupported language features explicitly.
