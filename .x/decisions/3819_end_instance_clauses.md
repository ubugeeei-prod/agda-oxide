# Inspect local definitions before expanding inferred records

At 213:7 in `Categories.Diagram.End.Parameterized`, the shallow
comparison of two deferred calls constructs a record when expanded.
Inspecting the arguments to completion took 5,885,822 and 5,878,480
steps in a development trace. The short probe also fell back at
190:7 before a local solution had been assigned.

Keep the same candidates and require replay-free success. For two
original pending spines with at least five arguments, allow up to one
eighth of the remaining fuel, capped at 8,388,608 steps. Keep the old
short probe below 2,097,152 remaining steps or at depth four and above.
Move the completed constructor recognition next to the other body checks.
The ordinary image comparison still handles mismatches and replay.

This alone reached the obligation at 186:26 but forced normal readback
of a five-field functor. The syntax and closure walk instead completed
in 21,923,749 visits. For plain function records of four to sixteen
fields in unique inference, allow 33,554,432 visits with at least
4,194,304 steps left. Each block of 64 visits still costs a step.
Keep the same depth and store guards. Any uncertain dependency still
requires ordinary settlement.

The larger deferred example and the four-field test both failed at
the old cutoffs. Exercise mismatch, a pending last dependency, small
records and low fuel in all four evaluation modes. The depth property
of the [finite model](3816_closed_depth_extension.md) is separate from
these executable checks.

## Local definitions during termination checking

Even after settlement, the first scan of the clause encountered
section copies such as `E.id`. Quoting every solution instead reached
the checker limit at 199:26. A diagnostic pass encountered 34 distinct
local bodies by its 1,536th solution. A 256-entry list cannot
cover this case. Expanding that list would make every lookup linear
in the larger bound.

For an inconclusive plain instance scan with at least 33,554,432
steps left, try the whole clause again when the first scan was spent
or more than 256 metas belong to the current scope. Keep the completed
boundary. Only open unsealed straight-line functions strictly before
the first actual group member. Check constants, bodies, solutions,
captures and the supplied arguments. Require decreasing definition ids
and allow at most 64 bodies with up to 64 binders each.

Use a fresh byte table for the last 65,536 solution slots at most.
Publish only after the whole solution is independent. Keep the 256
nested solution limit and the small list for older slots. This pass
charges one step per eight visits including leaves, stops after
67,108,864 visits and discards partial results. Any uncertainty returns
to ordinary clause inspection. The check for original instance terms
and the analysis of cyclic components still run.

The termination regression covers a copy applied to a recursive
argument, a later body that reaches a member and a deep independent
field. The release tests pass in all four evaluators. Keep the
conversion, settlement and termination changes together because the
intermediate versions expanded the same proof at greater cost.

## Allocation check

A first version allocated 24,634,856 bytes in the existing shared
type argument test, exceeding its 24,000,000 byte bound. Memprof
attributed the dominant samples to the callback in `elims`. Traverse
spines, environments and constructor fields directly. The same test
allocated 7,857,160 bytes with the new loops. Both figures come from
the development executable with temporary logging after the measured
`Check.run`. The separate profiling invocation sampled 0.005 of words
with ten stack frames. Keep the original test and allocation limit.

See the [control measurements](../bench/history/2026_12_24_end_instance_clauses/README.md).
