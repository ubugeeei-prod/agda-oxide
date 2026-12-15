# Preserve outer indices in local opaque signatures

A local definition `c : F ?n` can acquire its index from the enclosing
expression. An opaque signature `f : T _ c` then equates that index with a
fresh signature hole. Assigning the older variable to the new one leaves
the signature hole live at the seal. Graded Type Theory exposed this as
a missing signature diagnostic on the explicitly typed `FA′`.

While checking a deferred local opaque or abstract signature, remember
the first fresh meta. Prefer to solve an ordinary fresh variable with
the older one when both sides are flexible. Retain the existing priority
for kept variables and the opposite assignment fallback if the preferred
one is out of scope. Restore the previous boundary on every exit.

The signature still has to solve its own holes before the body. The
enclosing check still has to determine any inherited indices. On seven
reduced examples the four evaluators agreed with Agda 2.8.0 with
`--no-libraries --double-check` (three accepted, four rejected), including
an undetermined outer index, conflicting uses, and holes which only the
body could determine. The native declaration suite covers these boundaries.

[Package replay and cost](../bench/history/2026_12_15_sealed_indices/README.md)
record the effects. Whether to generalize this ordering beyond sealed
local signatures remains open.

## Specification and executable check

At d2a60d80, [SealedIndices](../../agda-oxide/semantics/core/unify/unify.agda)
models assignment availability as two Boolean inputs. It proves the
priority of kept heads, retention of the enclosing index in either
orientation, unchanged priority within a scope and fallback when one or
both attempts fail. This is a specification proof. The separate
OpaqueIndex example checks that a delayed local index is determined by
the enclosing result. The pre-fix checker rejects the example.

Agda 2.8.0 double-checked the file without libraries or saved interfaces.
All four evaluator modes checked 1,148 definitions. Seven mutations were
rejected by every checker, covering both mark boundaries, kept priority,
age order, fallback, blocked attempts and an inconsistent witness.
