# Search longer for a variable that lets pruning drop an argument

Before a metavariable is solved, `RigidSupport.prunable` looks in each of its
neutral arguments for a rigid variable that the solution cannot mention. If it
finds one, the argument is dropped. [Decision 3778](3778_solved_sparse_calls.md) limited that search
to 8,192 steps. A search that stops early keeps the argument.

`Graded/Modality/Instances/Erasure/Combined/Equivalent` of graded-type-theory
stopped at 1664:9 with an ambiguous constructor from `06d9737ad` on. A hidden
argument there still depended on a variable that pruning had not reached, so the
type of the constructor stayed unsolved.

The limit is now 65,536 steps (`pruning_steps`). The module needs between 8,192
and 12,000 for its largest search. All larger limits tried, up to 1,000,000,
accept it as well.

Searches charge the steps they take, so a declaration still stops at the budget
of its module.

[Measurements](../bench/history/2026_12_24_graded_regressions/README.md).
