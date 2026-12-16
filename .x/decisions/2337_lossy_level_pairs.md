# Defer lossy matching of two level operands

The carrier in Cubical.Algebra.GradedRing.Base fixes a join of two
implicit levels. Agda 2.8.0 in lossy mode chooses the operands in order.
A path to a type with explicit arguments distinguishes that choice from
the swapped solution. Ordinary mode leaves the levels unsolved.

A join is commutative and idempotent. Matching operands during conversion
broke GroupPath at line 226, where both levels of a dependent pair need
the whole join. Wait for declaration completion and all ordinary retries.
Try only two distinct open metas of the declaration against two bare
variables with zero shifts in an unguarded equation. Skip active rewriting
and operand capture. Keep both assignments only if read-only conversion
also verifies the whole join. Retry the pending obligations after each
successful trial. Keep the existing final checks for unsolved metas.

The [comparison](../bench/history/2026_12_17_lossy_level_pairs/README.md)
covers the order witnesses and both control files. Positivity still needs
a separate fix before the original module can be counted.
