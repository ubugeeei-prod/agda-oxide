# Which dependent values have to be built?

## 1. Follow the projection to the pair producer

The [bounded observer](observe.patch) on eb6076ae found two separate
evaluations of weq inside argument checking and a third evaluation
of snd weq by the backward function. In the both-directions control,
events 43 and 32378 each cost 3,178,828 steps. The first observed use
was projection. Event 64599 cost 3,178,830 steps outside both calls.
None was inside a conversion trial. Each of the first two had 616,462
lambda or Pi constructions, 430,820 freshness visits and zero readback
nodes. The same calls occur at Simulation lines 327–328.

The expensive application projects twice through compEquiv-snd-equiv-proof,
which passes its nine arguments unchanged to contr. Selecting the
corresponding helper before constructing the other field saves the work
even when the syntax occurs only once. The [operand controls](after_operands.csv)
use the [same generator and subtraction](../2026_12_13_dependent_demand/README.md).
Both rounds agree on the added steps.

| Added binding | Rigid now | Path in the earlier control | Path now |
| --- | ---: | ---: | ---: |
| First projection | 30 | 30 | 30 |
| Second projection | 31 | 3,178,865 | 5,494 |
| Forward | 71 | 3,179,301 | 5,930 |
| Backward | 85 | 6,358,128 | 11,386 |
| Both | 156 | 9,537,429 | 17,316 |

[Four alternating rounds](projected.csv) compare release binaries
from eb6076ae with the same CLI meter, before and after forwarding.
Fresh checks include imports. Percentages are medians of paired
changes. Allocations are cumulative bytes. Use the elapsed times as
local samples. Other processes can run on the same host.

| Root | Steps before → after | Wall | CPU | Allocation |
| --- | ---: | ---: | ---: | ---: |
| Two snd bindings | 7,865,522 → 1,466,198 | −52.43% | −52.51% | −68.60% |
| Cubes | 2,193,307 → 1,889,343 | −4.27% | −4.29% | −12.85% |
| Cubes.Subtypes | 1,688,061 → 1,384,097 | −10.12% | −10.15% | −17.81% |
| Slice.Base | 3,675,941 → 3,675,941 | +0.64% | +0.61% | <+0.01% |
| Categories.Isomorphism | 1,371,858 → 1,371,858 | +0.07% | +0.05% | <+0.01% |
| Data.Nat.Properties | 444,623 → 444,623 | −1.30% | −1.26% | <+0.01% |

The 100M-step Simulation run moves from invc≡toinvc (global count
5,725) to q (5,842). A separate conversion under q alone consumed
94,451,429 steps before the limit. Cumulative allocation up to failure
rose to 51.73 GB. This is not a completed workload.

## Replay and observation limits

Use the [meter and paired driver](../2026_12_13_cubical_sharing/README.md)
and [input controls](../2026_12_13_dependent_demand/README.md#replay)
with one native worker, the pinned Cubical fixtures, and the separate
f92da774dd687f717fd0db4e095768e1b73c7a8f upstream checkout. For profiles
only, apply observe.patch to eb6076ae in addition to the CLI meter.
Use MEASURE_ALLOC=1 for inclusive allocation deltas and TRACE_TERMS=1
for sampled large operands. Never use those builds for paired timing.

An event gives id, parent, phase, global count, origin, line × 10000
plus column, context level, evaluator depth, exit, trial, inclusive
and exclusive steps, allocated bytes, syntax visits, value builds and
bound visits. Totals are calls, inclusive steps, exclusive steps and
inclusive bytes. The active declaration label is the last observed
registration. On a step limit the active phase finishes unwinding
after the totals print. Do not add nested inclusive costs together.

Track values costing at least 1,000 steps by physical identity through
256 weak slots. Use bits 1, 3, 4, 5, 6, 7 and 8 for head, projection,
original and other point applications, escape, comparison and readback.
The highest recorded bit is only an observation. A miss, eviction,
escape, missing hook or truncated run leaves future use unknown.
The finish record includes skipped log entries beyond 2,048 and live
slot replacements. Syntax counts cover readback misses at the observed
constructors. Value counts cover lambda and Pi evaluation and projected
lines. They are not heap sizes. The observer is absent from production.

## 2. Check dependence before moving a field

In the Slice.Base scope the observer saw 831 parent tests (35,412
inclusive steps) and 2,340 moves (101,498 inclusive steps). The parent
test did not occur in the observed Woset, AbGroup or Cubes scopes.
The [five paired rounds](parent.csv) compare forwarding alone with
direct occurrence testing. Slice.Base fell from 3,675,941 to 3,675,395
steps and 1,839,961,512 to 1,826,358,992 bytes (−0.74%). Median paired
wall and CPU differences were −1.67% and −2.19%. Categories.Isomorphism
allocated 345,616 fewer bytes with +0.06% CPU. Subtypes and two snd
bindings had unchanged steps and allocation. Their paired CPU changes
were −0.27% and −0.08%.

## 3. Follow the projected line past its first opening

In the AbGroup.Base prefix through 220 the observer sees three domain
reads of 444,955 steps each during InducedAbGroupEquiv. Each includes
301,587 readback visits and 164,988 bound visits. The generated
environment contains ten outer variables. All three lines are opened
at their fresh point and escape in a neutral transport. Two are also
read back (use bits 338, versus 82 for the other). One live slot was
replaced. No absence of later demand can be inferred. Keep the level
and domain representations on escape.

A stack sample locates a 596,918-step solution read at Metas.settle.
A separate probe found a constructor at level 10 and a negative
term_has_meta answer. The pending-meta predicate can traverse this
value directly. The [three paired rounds](query.csv) use the occurrence
version as control. Both complete 172 definitions. Steps fell from
9,030,965 to 9,030,953. Allocation fell from 11,663,319,184 to
11,464,021,184 bytes (−1.71%). Wall was +1.69% and CPU −0.11%.
On Slice.Base, Isomorphism, the two projections and Cubes, allocation
fell 0.05–0.31%. This change primarily saves intermediate storage.

[Extending the face overflow table](allrecent.csv) to all large
family-mode quotations instead left steps unchanged, raised prefix
allocation by 8.63% and CPU by 19.61% over two rounds. Discard that
version. At the step limit on the full upstream root, the observer
finds a 75,335,452-step unfinished conversion in InducedAbGroupPath.
The [separate conversion samples](../../../decisions/0992_conversion_samples.md)
show why avoiding the earlier syntax alone cannot solve this limit.

## 4. Select only the demanded path operands

[Three paired rounds](guard.csv) compare direct pending-meta testing
with the additional path rule. Native steps fell 13.56% on Cubes,
16.90% on Subtypes and 10.82% on Slice.Base. Median paired CPU fell
3.68%, 9.66% and 6.51% respectively. The AbGroup prefix used 1.64%
fewer steps but 1.82% more CPU. In the [earlier](query_prefixes.csv)
and [later](guard_prefixes.csv) runs, adding lines 230–235 to Cubes
cost 290,234 and 269,114 steps. Most of the whole-file gain occurred
earlier or in imports.

The [second observer](faces.patch) applies to the optimized sources.
Use it separately from observe.patch and take the last eight maps in
Cubes. The [rows](face_maps.csv) give steps and the counts of left
endpoint, right endpoint, path body and neutral outcomes at the new
entry point. Restriction includes the initial read. The large shared
read fell from 267,972 to 252,456 steps. Inside it 62 path bodies ran
without endpoints and 69 neutral calls still needed their spines.
The other initial read costs zero. Each map sets one variable to an
endpoint. Levels 4, 5, 6 and 7 need respectively three, two, one and
zero body applications before the endpoint. The sixteen proof
applications together fell from 144 to 20 steps. All eight comparisons
still cost five steps each. None of this removes the shared first read.

## All four changes

Use the [same paired driver](../2026_12_13_cubical_sharing/compare.patch)
for the [four rounds](combined.csv) on the 37d1d3c3 base, including its
nested point changes in both binaries. Apply only the production
changes for the four decisions to build guard163. Use pre163 for
the unchanged binary. All completed checks matched the expected
summaries. Percentages are medians of paired changes.

| Root | Steps before → after | Wall | CPU | Allocation |
| --- | ---: | ---: | ---: | ---: |
| Two snd bindings | 7,865,522 → 1,340,467 | −52.56% | −52.72% | −69.39% |
| Cubes | 2,193,307 → 1,633,197 | −10.56% | −10.51% | −23.43% |
| Cubes.Subtypes | 1,688,061 → 1,150,235 | −19.57% | −19.32% | −31.83% |
| Slice.Base | 3,675,941 → 3,277,731 | −5.55% | −5.38% | −7.10% |
| Categories.Isomorphism | 1,371,858 → 1,278,029 | −2.97% | −3.28% | −5.29% |
| Data.Nat.Properties | 444,623 → 444,623 | +3.26% | +4.04% | −0.01% |
| AbGroup.Base through 220 | 9,082,269 → 8,883,068 | +0.27% | +0.21% | −2.21% |

A [16-round control](nat_control.csv) on Data.Nat.Properties alone
gave −0.85% wall and −0.56% CPU. The timing effect is inconclusive.
The [original prefix run](base_prefixes.csv) and the optimized one
put the cost of AbGroup lines 217–220 at 7,134,504 and 7,110,589
steps respectively. The [next prefix](final_selectors.csv) through
223 still exhausts the step limit.

## Inventory and resource limits

The [successful inventory](inventory.csv) covers the 163 accepted
Cubical v0.9 roots at [37d1d3c3](../2026_12_13_package_coverage_37d1d3c3/README.md).
Use the [earlier inventory driver](../2026_12_13_cubical_sharing/inventory.patch)
with that input and expected count. Run the baseline in native mode
and the candidate in reference, cached and native modes. All expected
summaries matched. Cached and native steps agreed. In native mode,
steps fell on 162 roots and stayed constant on one. No root allocated
more. Summing the fresh processes counts common imports repeatedly.

| Scope | Native steps | Allocated bytes | CPU seconds |
| --- | ---: | ---: | ---: |
| Before | 62,290,643 | 42,334,728,152 | 14.108 |
| After | 57,424,238 | 39,814,377,480 | 13.791 |
| Change | −7.81% | −5.95% | −2.24% |

Excluding Cubes, Cubes.HLevels, Cubes.Subtypes and Slice.Base, the
other 159 roots still used 5.35% fewer steps and 4.16% fewer bytes.
This is one pass with concurrent work. Use paired runs for timing.

[Peak RSS](rss.csv) comes from separate fresh processes under
`/usr/bin/time -lp`. The two snd bindings fell from 187 to 150 MB.
Slice rose from 131 to 141 MB. The AbGroup prefix rose from 1.38 to
1.48 GB. On the full upstream files the 100M-step limit was unchanged.
Both exited with resource status 3. No timing comparison across those
failures can establish completed throughput.

| Upstream root | Cumulative GB before → after | Peak RSS GB before → after |
| --- | ---: | ---: |
| Woset.Simulation | 15.81 → 51.44 | 0.23 → 3.50 |
| AbGroup.Base | 38.99 → 38.47 | 2.00 → 1.96 |

The [limit samples](limit_samples.csv) use faces.patch with a 50-frame
stack every 2²³ remaining steps at a tick. They report the latest two
registrations, which are not completion markers. In Woset the last
sample is under q at origin 11776, after registration of is-ret. Of 12
samples, 11 include transport, nine open_record_line and seven
Rename.rename_with. In AbGroup, InducedAbGroupEquiv-snd precedes
InducedAbGroupPath at origin 2878. Nine samples include same_spine.
These counts overlap. Periodic sampling, bulk charges and the stack
limit can hide work. Neither the size nor the owner of a retained
object follows from a stack sample.

## Integrated verification

With the intervening guarded path checks at 8087cd60, repeat the
inventory using the [166 accepted roots](../2026_12_13_package_coverage_8087cd60/README.md)
in reference, projection, cached and native modes. All four CLI
summaries matched each expected result. [Cached and native step counts](integrated_steps.csv)
coincided on every root. The negative driver also matched the original
diagnostics and exit status 1 in all four modes on nonvariant_alias,
nonvariant_argument and the pinned AbGroup.Base and Equiv.Properties.
The latter fixtures differ from the upstream resource controls.

`./x check --full` passed 4,746 native tests and 138 safe Agda
specifications. The executable cases and specification equations
provide different evidence. Neither establishes end-to-end refinement.
