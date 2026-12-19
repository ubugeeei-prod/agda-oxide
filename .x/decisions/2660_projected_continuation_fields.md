# Refute an eta rule through relevant continuation fields

Calf tries the right unit rule before the rule for binding a return
value. In InsertionSort and MergeSort.Split the repeated argument of
`F` contains a family. Untyped comparison of that family cannot decide
the rule. Its final continuation returns a pair with a new list or a
new permutation proof. Neither is the corresponding projection of a
fresh pair.

When an application pattern containing only repeats is inconclusive,
look past plain variable bindings to a final opaque function pattern
with repeated captures. A definite mismatch can reject the rule.
A match cannot discharge the earlier comparison. Preserve an undecided
result and any earlier blocker. Never skip a pattern that introduces a
binding.

Extend the [continuation comparison](2631_singleton_continuations.md)
to look for an observable data constructor in the lambda result's
argument. Start at the expected eta record, follow only relevant
projections without rewrite rules, and require a fully applied
constructor without rules in a defined Set datatype. The opposite
projection of a fresh variable is neutral. Exclude Prop, including
when a type synonym hides the sort. Spend at most sixteen field visits
and open at most sixteen parameters per sort check, charging the
ordinary work and depth budgets.

Agda 2.8.0 and the [regressions](../../agda-oxide/semantics/elab/declarations/rewriting_reduction_test.ml)
agree on changed fields and reject the fallback for an unchanged field,
an irrelevant field and a proof in Prop. The last three cases do not
establish a positive match for arbitrary eta records. General conversion
of repeated families and the implicit argument in MergeSort.Merge at
104:96 remain open. See the [package checks and controls](../bench/history/2026_12_19_calf_sorting/README.md).
