# Skip variable gaps four environment cells at a time

[Environment traversal](0852_application_environment.md) retains the suffix
following the last variable during application evaluation. Adjacent
variables use it directly. A gap or a restart requires finding another
suffix. At ff0fa3d9 a macOS sample at 1 ms intervals found
Eval.drop_variables at the top of 134 of 3520 main thread samples for
Data.Rational.Solver and 9 of 509 for Cubical.Foundations.Cubes.Subtypes.

Keep the zero-offset return before inspecting the list. Following the
[existing lookup strategy](../bench/history/2026_12_11_unrolled_environment_lookup/README.md),
skip four cells when both the offset and the remaining list permit it.
Resolve the last one to three cells directly. Every successful branch
returns the original suffix, including the empty list at the exact end.
The guard on subtraction prevents underflow. Other indices still raise
the same unbound-variable error. No argument evaluation, step charge or
environment lifetime changes.

The native test compares physical suffixes for lengths zero through 17
and checks invalid offsets including both machine integer extremes.
The compiler checks the normal path for zero allocation. The
[paired measurements](../bench/history/2026_12_13_environment_gaps/README.md)
include exact step boundaries, Agda controls and rejected alternatives.
The cost of following a long linked list is still linear in the gap.
Whether a different representation helps enough to justify its cost for
short environments remains open.
