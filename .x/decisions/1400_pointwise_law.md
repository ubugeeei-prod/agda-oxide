# Infer the target relation before a pointwise law

In [the Posets curry proof](https://github.com/agda/agda-categories/blob/02be9337ad5bf0dedae84cefd58b11f25b18855a/src/Categories/Category/Instance/Properties/Posets.agda#L226-L231),
`mkPosetHomo _ _` leaves both posets to inference. The target poset
orders maps pointwise. Its relation introduces an implicit argument
after the explicit premise of monotonicity. Checking the final lambda
before that relation is known specializes the body at a metavariable,
losing the universal quantifier.

Reuse the [application planner](../../agda-oxide/semantics/elab/expressions/heads.ml)
for a leading explicit hole and an ordinary final lambda when the
expected type exposes a defined record. Check dependent operands in
order. For an independent last argument, compare the result to the
expected type before checking the lambda. This gives the proof its
actual domain and codomain. Argument visibility, erasure, conversion
and outstanding obligations still use the existing checks.

[Five reduced cases](../../agda-oxide/semantics/elab/expressions/heads_test.ml)
exercise implicit insertion, a written hidden binder, a fixed coordinate,
an extra argument and a missing proof. The [comparison](../bench/history/2026_12_15_pointwise_law/README.md)
includes the original file and a common control. A map argument that
itself requires the target type before it can be checked remains open.
