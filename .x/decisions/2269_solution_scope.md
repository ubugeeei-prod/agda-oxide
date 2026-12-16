# 2269. Share projected solutions at one assignment state

GroupPath repeatedly opens a solved metavariable to expose a projection
during conversion, then opens it again to check the type of the
solution. Sharing only inside one global reduction, as in
[2267](2267_nested_calls.md), does not span those demands.

In lossy inference, use the entry state of the existing record-line
scope. Enclose obligation settlement in one such scope. Definitions
remain fixed during settlement. An assignment moves the solved count
away from its entry value. A rollback restores the assignments as
well as the count. While the count differs, a nested reduction may use
a fresh private table but cannot publish into the original one. Restore
the previous table on both exits. Keep line reading, operand capture
and active rewriting outside this optimisation.

Move the shared operations to Eval_limits and keep the Eval_sealed
alias. Separate 128 slots for completed solution applications from
the 128 for global calls. Index solutions by the complemented meta ID
and test the original flexible value, including every elimination,
with the same exact bounded argument comparison. Store only applications
costing at least 4,096 steps. Preserve the retained outer call before
forcing. Argument comparison and full forcing now share this operation.
The completed-result model in eval_sealed.agda assumes the evaluator
stays fixed. Its proof does not establish the implementation's rollback
invariant.

Use 256 four-way buckets for live lossy bounds to limit repeated walks
of large shared graphs. This raises the maximum pair of arrays from
256 to 1,024 words each, still allocated on demand. Other modes of
call inference keep their previous size. All depth, traversal and
checker budgets remain in force.

[Trials](../../agda-oxide/semantics/core/unify/unify_trials_test.ml)
exercise different arguments, a temporary assignment, rollback, a
permanent assignment and scope exit in all four evaluation modes.
[Measurements](../bench/history/2026_12_16_group_path/README.md)
cover the original files and record both timing and memory changes.
Can we make the result less sensitive to collisions when other modules
load first?

All 3,050 core, elaboration and upstream fixture cases passed. The
22 previously passing Cubical controls using lossy inference retained
byte-identical reports. Agda 2.8.0 and four local evaluator modes
accepted the existing application, limits, sealed, injectivity,
trial and solution models.
