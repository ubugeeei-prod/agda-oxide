# 3409. Compare retained calls exposed by a solution

In TypeTopology a solution exposes the same application
of `τ` that occurs on the opposite side of an equation.
The initial syntactic comparison saw a metavariable. Trying
to infer arguments then computed polarity for the clauses
of a call whose inputs already matched.

In lossy inference, repeat the bounded syntactic comparison
only when opening a solution exposed a call. Compare the
original exposed values. The existing comparison checks
the whole spine and cannot assign a metavariable. A
difference or a failed probe still goes through conversion.
The regression compares both orders and changes a relevant
argument under each evaluator.

A diagnostic build at `d44ab2ab1` with this change reached
`τ-lemma₂` before exhausting the step budget. The earlier
trace at `e9f78a492` with the partial application change
had stopped in `τ-⊥-no-preds`. What work remains in the
second comparison? See the
[measurements](../bench/history/2026_12_21_exposed_lossy_calls/README.md).
