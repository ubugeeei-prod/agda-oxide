# 2272. Share transport bounds inside one lossy reduction

After [2270](2270_global_call_buckets.md), checking GroupPath through
Exact still exhausted the default budget. A family can open several
transport lines inside a single call. When a new assignment disables
the outer bound table, those lines each start their own traversal.

Let the outermost reduction in Calls.within borrow the existing
with_line_bounds scope. Calls.within is used for lossy reduction when
the surrounding record scope cannot serve the current assignments.
Keep the existing table if its solution count agrees. Otherwise start
empty, allocate only after the usual traversal threshold, and restore
the previous table on both exits. No line opening or other record
observation is enabled. Keep the same work charges and depth checks.

Use a constructor whose first field is an unsolved metavariable in
a rollback trial. A solution raises the bound from five to nine.
The repeated walk inside the trial previously cost 257 steps and now
costs one. An interrupted reduction leaves no result behind. A second
call starts cold, and rollback recovers the original bound in one
step. Leaving the outer operation discards that result too. All four
evaluator modes exercise these transitions.

[Measurements](../bench/history/2026_12_16_reduction_bounds/README.md)
separate default acceptance from the equal-output timing comparison.
Can more calls share traversal work without keeping any speculative
state after rollback?

All 3,052 core, elaboration and upstream fixture cases passed. The
22 existing lossy Cubical controls kept identical reports. Agda 2.8.0
and all four local modes checked the unchanged application, limits,
sealed, injectivity, trial and solution models.
