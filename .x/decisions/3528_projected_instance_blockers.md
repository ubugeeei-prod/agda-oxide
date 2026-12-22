# Check dependencies of projected instance arguments

The equality used in `X` in
`Ordinals/Exponentiation/Taboos.lagda` leaves a projected argument
whose proof contains a large transport. Computing the wake set during
instance search ran out of steps in the ordinary full readback.
The first 32,768 visits only found the head. A longer walk observed two
more dependencies, but still had not visited an earlier argument.
Stopping at either point would miss a possible wakeup.

Keep the normal readback and its fallback. Only after the bounded walk
in lossy mode runs out, allow up to 524,288 visits to a solved argument
of an open application. Certify the observed set against the stored
solution before skipping a remaining subtree. Read the other operands
separately. A completed call with a blocked final argument can also
reuse dependencies already observed on this equation. Look through
the argument spines and local definitions, checking the earlier store
for stability. The syntax walk bounds possible dependencies. It never
adds a blocker merely because an unused argument mentions a hole.

Limit certification to 32 observed blockers, depth 256 and 2²² visits.
A diagnostic walk took 2,167,579 visits for the solved argument
(2,026,725 remaining). Keep the ordinary record walk at 2²¹, charge
the same global step budget and retain full readback for any uncertainty. The independent
trial rollback and the wake policy in [1171](1171_instance_blockers.md)
remain unchanged.

Tests check a dependency at the far end of a shared tree, an earlier
argument, a local helper behind a blocked call and a subsequent solution.
The pinned file still exhausts the checking budget in reference mode.

See the [control measurements](../bench/history/2026_12_22_projected_instance_blockers/README.md).
