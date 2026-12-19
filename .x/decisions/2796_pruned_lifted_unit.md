# Solve a pruned function body at a lifted unit

In Equality's proof that the lifted unit is modal, pruning a
function metavariable leaves its body in a smaller scope. The
previous rule could fill a fieldless record. A unary wrapper of
such a record also has a closed constructor expression.

Keep the original birth, frozen variable and generalized variable
guards. Ask the singleton checker only for a defined eta record
with at most one field. Accept only a bare constructor or one
constructor applied to another. This excludes placeholders for
irrelevant fields. The regular unifier must accept the solution.
Keep the separate expansion of pruned indices limited to empty
records.

Agda 2.8.0 and the checker accept the lifted unit and reject both
a lifted Boolean and a wrapper without eta. Generalization,
metavariable, instance, declaration and elaboration tests passed.
Modality.Basics now reaches line 1410. The binding tree control
used slightly more user CPU and peak memory. Both decreased on
the function universe control.

See the [control measurements](../bench/history/2026_12_19_pruned_lifted_unit/README.md).
