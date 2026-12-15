# Refine a first projection against a nullary constructor

At Data.List.Countdown lines 71 and 74, a wildcard hides a decision
record. Matching the proof with `refl` requires `true ≟ w .does`.
Agda 2.8.0 applies `EtaExpandVar` in `Agda.TypeChecking.Rules.LHS.Unify`
to the flexible record. Its remaining proof field depends on the
Boolean that the equation determines.

Reuse the [index unifier's](../../agda-oxide/semantics/elab/constraints/indices.ml)
record reconstruction in either orientation. Check the registered
first projection of a flexible eta record, the relevance and erasure
of the slot and field, and the field type at the record parameters.
Require an unerased nullary constructor of that non-indexed datatype
and agreement with the equation type when known. Preserve the other
fields and keep the slot bound while any of them still refer to it.
Later projections and constructors with arguments remain outside this rule.

Agda 2.8.0 double-checked the original module and
[Selected.keep-β](../../agda-oxide/semantics/elab/constraints/indices.agda).
All four agx modes checked both files (85 and 348 definitions).
The [tests](../../agda-oxide/semantics/elab/constraints/indices_test.ml) cover both
orders, a with-function, the dependent result and the computation rule.
On ten reduced examples, Agda and each evaluator accepted five and
rejected five, including a wrong payload index, disabling eta and a
spurious absurd pattern.

A separate inference issue remains. After refinement, `d .payload`
works, but `payload d` can leave an implicit record parameter unsolved.
Supplying the parameter explicitly also works.

[Paired measurements](../bench/history/2026_12_13_first_field_constructor/README.md)
use an explicit record pattern to compare completed checks.
