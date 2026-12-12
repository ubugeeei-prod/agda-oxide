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
