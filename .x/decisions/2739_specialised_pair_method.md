# 2739. Compare specialised pair methods after solving carrier levels

When the carrier of an eliminator is a record of functions,
matching the specific instance can fix both the domain and
codomain levels. Two comparisons of identical rigid variables
can remain ahead of the pending universe join.

For [function carrier ranking](2651_function_carrier_overlap.md),
skip only a prefix of unguarded, same-depth comparisons whose
sides force to the same rigid variable without eliminations.
Keep at least one new comparison for the existing join check.
The old queue is a hard boundary. Ranking does not change the
queue, grant overlap permission or assign the candidate.
The chosen method must still check on commit.

Agda 2.8.0 and the release checker agree on a boxed dependent pair
representing a map, an ill-typed call and an ambiguous variant
without permission to overlap. [Bishop.Weak and control runs](../bench/history/2026_12_19_cubical_mini_bishop_weak/README.md)
exercise the package checker.
