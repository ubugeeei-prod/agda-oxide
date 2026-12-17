# 2360. Stop a call trial when its pending equations cannot be retried

In the surjectivity proof of Cubical SuspensionMap, comparisons of
congruence and double composition repeatedly reconstructed large
suffixes of calls. They then rolled back because a nested operand had
already postponed an equation. One diagnostic sample attributed more
than 59 million steps to one unsuccessful comparison.

Only a speculative comparison of retained calls in lossy inference
uses the early exit. The enclosing trial accepts a result only if its
pending list is the original one. Each nested trial rolls back only
its own work. No later operand can remove an earlier sibling's entry
from that list. The only retry at the end of the spine takes a single
unguarded, direct flexible equation, with the same level and inversion
depth. Test its shape before spending work on another argument. Keep
going even if the flexible head is unsolved at this point, since a
later argument may solve it. Check the solution again at retry time.

If the queue still differs, skip inspection of the images. Inspection
cannot solve the pending equation. Both a mismatch inside the trial
and a pending result restore the saved state. Neither establishes
inequality of the original terms. Ordinary conversion still compares
their images. The general argument walk has no early exit.

The [model](../../agda-oxide/semantics/core/unify/unify_trials.agda)
shows that the blocked queue summary is stable under extension and that
both outcomes restore the same snapshot. It leaves fuel distinct. The
native controls cover the retry guard, a nested delay followed by a
costly suffix, preservation of a prior queue and a step limit reached
outside the speculative comparison. See the
[full module checks and controls](../bench/history/2026_12_17_cubical_suspension_map/README.md).
