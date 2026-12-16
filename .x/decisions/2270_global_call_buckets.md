# 2270. Separate more global calls in lossy reductions

[2269](2269_solution_scope.md) left the cost of checking GroupPath
sensitive to the order of imports. Loading it through the unit group
still exhausted the default budget. Global IDs assigned during loading
select the bucket, so adding imports can displace an unrelated call.

Use six low bits of the global ID instead of four. Look through at
most three entries per bucket instead of eight. This keeps more distinct
callees apart and limits operand comparisons for a single call.
Reserve 32 two-way buckets for solved applications, down from 64.
The whole table still has 256 slots. Keep exact matching, depth and
assignment checks, and rollback lifetime unchanged. Exercise eviction
at the boundary between global and solution slots in both directions.

Keep the 512-step admission threshold. Raising it to 1,024 broke
nested sharing and exhausted the existing rigid partial call test's
budget. A diagnostic build with 32 four-way global buckets ran out of
steps on GroupPath. With 64 four-way buckets and the original 128
solution slots the unit group passed, but the larger table cost more
instructions on all four smaller controls. The
[measurements](../bench/history/2026_12_16_unit_group/README.md)
include that variant.

How much of the remaining cost comes from repeatedly opening a family
after solving another metavariable?

All 3,051 core, elaboration and upstream fixture cases passed. The 22
existing Cubical controls using lossy inference kept their exact reports.
