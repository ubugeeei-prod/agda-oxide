# 2864. Restrict numeral walls before reading their values

Rechecking Combinatorics and Quiver.Reachability exposed a
regression in their shared import Data.Fin.LehmerCode. A sample
of the [literal rule](2851_partial_universe.md) showed recursive
readback below the face check. Quoting the whole side also
normalizes branches discarded by the restriction.

Reuse the bounded specialization of live captures from
[2858](2858_product_walls.md). Apply the restricted side to the
fresh composition coordinate and proof. Leave the box neutral
when specialization fails or a numeral differs. The unit case
places a chain of 256 applications on the opposite wall and
checks both possible numeral comparisons within 128 steps.
The opposite endpoint still computes with a larger allowance.

How much work can be shared across restrictions of one side? See the
[measurements](../bench/history/2026_12_20_cubical_literal_capture/README.md).
