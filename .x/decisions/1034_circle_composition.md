# Circle composition and nested faces

A split on the circle must compute on a homogeneous composition to
check winding numbers. Follow Agda 2.8.0's createMissingHCompClause
in Agda/TypeChecking/Coverage/Cubical.hs for constant motives. Detect
a path branch by the extra coordinates in its checked case tree. Map
the split over the system and the base. This covers a first split into
a universe or a closed nonindexed datatype and one fixed argument of
the same datatype. Leave dependent motives and rewrite systems alone.

Compare the two partial systems on their extent at a fresh interval,
checking the carrier, level, extent and base too. Keep flexible systems
whole for inference. The regression changes a single side, the fixed
argument and the result of transport separately.

Retain earlier coordinates inside exposed arguments when a second
split opens a line or a square. After a restriction, read the actual
split slot in the refined environment. This lets an earlier point case
compute even when the split is inside a pair or a meridian. Require
each boundary separately. Both Agda and agx reject changes to either
coordinate of the nested line and a swapped coordinate of the two
argument eliminator. General dependent composition remains open.

See the [corpus and timing evidence](../bench/history/2026_12_13_circle_composition/README.md).
