# Avoid forcing rigid solutions twice in retained calls

Apply the [bounded head test](2251_rigid_solutions.md) to retained
calls in unique inference outside faces. The index needs only
metavariables exposed at the head. A solved lambda returning a
constructor cannot supply such a key, even when it has an open
argument. Keep the subsequent full solution and argument checks.

A diagnostic run of Circle.Induction reached the coverage index with
17,792 metas. Forcing a solved application there crossed the heap
monitor. The head test recognized the retained nine-argument solution
without evaluating its proof. The release still exhausted its budget
later. No file is added to the inventory.

The native case distinguishes absent solutions, lambdas, aliases,
open arguments, constructors, projections and face contexts in all
four evaluators. The focused suite passed 198 metas tests and a level
differential. The incremental check passed 8,783 tests and 476 safe
specifications.

See the [control measurements](../bench/history/2026_12_22_retained_rigid_index/README.md).
