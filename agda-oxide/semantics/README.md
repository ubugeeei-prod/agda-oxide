# Shared semantic infrastructure

Own resolution, elaboration, checking, checked terms, and semantic queries here.
Checking and proof assistance use the same type checker. Formatting and linting
may query semantic information without depending on native compilation. Language
server requests retain the same source origins and snapshot ownership as other
services. Native lowering consumes checked terms after these stages succeed.

| Component | Responsibility | Public library |
| --- | --- | --- |
| [`core`](core/README.md) | Terms, values, case trees, levels, conversion, and metavariables | `agx-semantics.core` |
| [`scope`](scope/README.md) | Namespaces with fixities and the operators in scope | `agx-semantics.scope` |
| [`library`](library/README.md) | Embedded sources of the builtin modules | `agx-semantics.library` |
| [`elab`](elab/README.md) | Implicit arguments, case trees, with/rewrite, positivity, and termination | `agx-semantics.elab` |
| [`navigation`](navigation/README.md) | Resolved name occurrences of a checked source for hover and go to definition | `agx-semantics.navigation` |
| [`check`](check/README.md) | Scanning, parsing, and elaborating a source with its imports | `agx-semantics.check` |
| [`dump`](dump/README.md) | The human-readable checked HIR dump | `agx-semantics.dump` |

The [JIT package](../jit/README.md) consumes these libraries. EvalJIT
experiments use evaluator operations and live terms. RuntimeJIT starts
with a checked program. The checker builds independently of both.

Keep specifications and tests beside each implementation. A checked mathematical
model does not establish executable refinement; document the current proof
boundary and unsupported language features explicitly.
