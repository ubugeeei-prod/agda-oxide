# Skip rigid solutions when indexing holes

Before settling obligations we index which unsolved metavariables
already have a type. Forcing every solution to build this table
evaluates large arguments again in the subsequent type check. In
GroupPath these include the operands of partially applied composition.
Saving sixteen large results instead cost over a gigabyte of peak
resident memory in a diagnostic build.

For lossy inference, inspect at most 64 nodes through applications,
solved lambdas and straight-line function bodies. Count supplied
arguments and consume one per binder. A constructor, a remaining
lambda or an unsaturated clause binder cannot expose a metavariable.
Omit only those entries. Projections, case splits, unknown heads,
exhaustion of the inspection, capture and rewriting retain ordinary
forcing. The second pass still forces and checks the solution. In
particular it may discover an unsolved argument under the rigid head.

The colocated Agda proof models the argument count and the exclusion
of holes. It assumes the straight-line fragment and does not verify
the evaluator. The native test exercises all four modes and a lower
resource limit. Unsolved arguments and an ill-typed tree still fail.

[Measurements](../bench/history/2026_12_16_rigid_solutions/README.md)
include a small instruction increase on Sigma. What makes opening
record families under the two group equivalence eliminators so costly?

## Keep the head inspection with the other metavariable checks

The [codomain level change](2252_open_level_atoms.md) brought
metas_solutions.ml to 678 lines after integration. Move the
predicate and its Agda model into metas_checks.ml and
metas_checks.agda. Metas still exports the predicate. The two
implementation files now have 387 and 643 lines. Keep the end-to-end
cases at the settlement boundary.
