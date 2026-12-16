# 2274. Reuse calls between operands of one expression

When checking IntMod, two frequent GroupPath dependencies occupied
the same three slots. The global indices 6347 and 4491 both end in
11 modulo 64. Fold the next six bits into the low six when selecting
a bucket. Keep exact identifier and operand comparisons, three ways
per bucket, the separate solution slots and the total of 256 slots.

An application evaluated directly can have two operands with the
same expensive call. Starting and discarding a table inside each
operand repeats that work. In lossy inference, start the existing
reduction scope around the application or projection when there is
no active reduction or current conversion scope. Keep rewriting,
operand capture and line reads out of this path. Evaluation does
not solve metavariables. Restore the previous tables on normal and
exceptional exits, before conversion can make a new assignment.

Exercise both direct evaluation and the surrounding function call
in four modes. Unequal operands still pay for both calls. A second
evaluation starts cold, and one step short still exhausts fuel
and leaves no table. Exercise replacement with identifiers that
collide under the new index and with the adjacent solution buckets.

All 3,053 core, elaboration and upstream fixture cases passed, and
the 22 lossy Cubical controls produced identical reports. Agda 2.8.0
and all four Agda Oxide modes checked the six unchanged models from
[2272](2272_reduction_bounds.md). The [measurements](../bench/history/2026_12_16_expression_calls/README.md)
include the cost on smaller inputs. Can we avoid the extra scope
checks for expressions without repeated calls?
