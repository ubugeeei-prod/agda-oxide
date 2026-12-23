# Remember unrecoverable argument delays within a lossy equation

Nested calls in Diagram.End.Fubini repeatedly compare wide record
arguments and leave an unrecoverable delay. The next argument
already aborts the trial in this case. Remember that outcome inside
one equation. Never use it to discharge a comparison. A match aborts
the speculative call and ordinary conversion still checks the images.

Require a completed callee, the same argument position and ordered
input graphs, the same origin, binder level, depth, argument depth,
inversion context and pending list. Require the same assignments,
rollback epoch and meta count. Exclude rewriting, capture, paths,
line and endpoint reads, and a flexible scrutinee. Discard the entry
when the equation ends. A nested equation gets its own empty list.

Keep at most 16 failures of comparisons costing at least 1,024 steps
and share a 1,024-step graph probe across the candidates. Retain
nothing from an assignment, retraction or new meta. A delay that a
later argument could resolve, including paired endpoints, stays on
the ordinary path.

All 464 unifier cases passed, including changed arguments, positions,
argument depths, assignments, retractions and equation boundaries in
four modes. The [selector](3842_lossy_rigid_image_input.md) still
infers its unused input. The combined check passed 804 safe
specifications and 10,170 native tests.

Fubini still reaches the checker limit at 105:36. How much of the
remaining cost is in distinct comparisons?

See the [control measurements](../bench/history/2026_12_24_delayed_trial_arguments/README.md).
