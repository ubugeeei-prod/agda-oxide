# Transport comparisons and the size of captured environments

[Decision 2487](../../../decisions/2487_transport_windows.md) describes
the change to shared conversion. The experiment keeps the same proof
obligations, graph matching and limits on failed probes as the
[previous comparison](../2026_12_18_transport_bases/README.md).

## Completed Woset check

Both runs check all 288 definitions of [Simulation.agda](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Relation/Binary/Order/Woset/Simulation.agda).
Root steps exclude imports. The [process measurements](processes.csv)
include startup, imports and shutdown. Each process column reports
the median of three fresh native runs on macOS arm64.

| Metric | Previous | Changed | Change |
| --- | ---: | ---: | ---: |
| Root steps | 202,853,563 | 195,153,834 | −3.80% |
| Instructions retired | 435,276,804,638 | 418,960,785,408 | −3.75% |
| Process peak RSS in bytes | 968,130,560 | 962,789,376 | −0.55% |
| Maximum words reachable from the table | 4,180,451 | 1,787,202 | −57.25% |
| Diagnostic allocated bytes | 62,243,567,200 | 59,701,370,352 | −4.08% |

The two RSS ranges overlap. The last two rows come from separate
instrumented runs. The graph probe counts each shared block once within
a snapshot, including blocks still reachable elsewhere. It measures
exposure to large graphs. Releasing a table reference can leave the
block live through other roots. Process peaks and incremental live
bytes cannot be inferred from that count.

All 284 assignment samples agree outside the two cost fields. Both
runs finish with 65,573 assignments, 69,968 metas and 4,333 retractions.
Reference, cached, projection and native modes produce identical success
output. The native check succeeds at 195,153,834 steps and reports
resource exhaustion with exit 3 at 195,153,833. The default 100 million
steps remain insufficient. With the [invalid final proof](../2026_12_18_forwarding_metas/README.md#completed-check)
both Agda 2.8.0 and the changed executable reject the source at 934:27.

## Remaining work

| Counter | Previous | Changed |
| --- | ---: | ---: |
| Steps at line 676 | 79,791,031 | 75,988,380 |
| Steps at line 684 | 80,321,900 | 76,539,174 |
| Unprojected base inspections at the two calls | 2,395,051 | 2,234,529 |
| Exclusive steps in those inspections | 68,232,241 | 62,371,916 |
| Inspections with at least 100,000 exclusive steps | 401 | 363 |
| Exclusive steps in those large inspections | 58,611,501 | 52,693,315 |
| Admissions in the full check | 312 | 360 |
| Hits in the full check | 518 | 556 |
| Hits at the two calls | 504 | 542 |
| Steps spent on successful searches | 2,074,086 | 2,203,446 |
| Misses with positive cost | 736 | 459 |
| Steps spent on failed searches | 455,741 | 442,426 |

Each nested step belongs to the innermost observed operation.
The 363 inspections still account for 27.00% of the root. Searches
spend 116,045 more steps overall. Both totals include this cost.
The longest search still spends 8,192 steps.

## Why the fields stay together

On the previous build the field probe finds 439 paired visits at the
two calls with both fields at or above the logging threshold. Of those,
401 have at least 100,000 exclusive steps summed over their fields.
The first visited field contributes 27,205,024 exclusive steps across
the 439 visits and the second contributes 33,953,154.

In a separate graph sample at token 11,452 with 64,654 assignments,
65 of 183 visits exceed 200,000 words summed over both operands.
Within those 65 visits the blocked field alone reaches 37,532,800
of the 37,591,472 words reached by both fields. Each operand and
visit counts separately. Repeated subgraphs across visits can
contribute several times.

| Trial on the earlier revision | Root steps |
| --- | ---: |
| Original 32 whole comparisons | 202,853,563 |
| 32 individual fields | 214,523,278 |
| 64 individual fields | 193,909,755 |
| 32 whole comparisons with separate field probes | 201,749,705 |
| 64 whole comparisons with the width guard relaxed | 190,041,693 |

The 32-field trial used 460,630,727,620 instructions and a peak RSS of
1,032,994,816 bytes in one plain run. The partial trial finds only
12 of 942 logged pairs with a hit on just one field at the two calls.
In the relaxed 64-entry trial the table reaches over 17 million words
before an admission. [Reuse distances](distances.csv) in that trial
show 109 hits beyond the 16th position for environments of at most
14 cells. All 26 hits with a largest environment of 18 cells use the
newest entry. All 20 with a largest environment of 19 use one of the
three newest.

These measurements motivate a short queue for wider captures. The
implementation uses the total over the four direct fields. A total
through 22 covers most of the frequent 14 and 8 cell pairs. Totals
from 23 to 32 get a three-entry queue. Switching classes drops the
previous queue. On the earlier revision, retaining a mixed prefix
with 24 entries for totals through 24 and three through 32 used
194,756,405 steps and reached 2,801,640 words. Keeping that prefix
with a compact threshold of 22 used 194,756,333 steps and reached
2,287,986 words. Releasing the previous class costs 397,501 steps
against the latter trial and reduces the largest snapshot to 1,787,202
words.

## Controls

The [same five controls](../2026_12_18_forwarding_metas/README.md#completed-controls)
complete with byte-identical output per root in all 30 plain runs.
The module totals sum the reported steps for every completed module
in the process, including the root.

| Root | Root steps in both | All modules before | All modules after | Instructions | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| hex | 7,236,408 | 19,995,146 | 19,995,146 | −0.069% | +0.002% |
| sn | 2,515,940 | 16,007,330 | 16,007,330 | +0.073% | +0.029% |
| nat | 4,638,570 | 8,395,304 | 8,395,304 | +0.071% | −0.032% |
| join | 122,508 | 11,008,118 | 11,008,118 | +0.024% | +0.062% |
| poly | 33,243 | 110,249,138 | 103,612,317 | −5.343% | +9.396% |

The polynomial check has four new admissions and 14 hits during
imports. Each affected pair captures 8 and 20 cells. Peak RSS
increases from 1,239,449,600 to 1,355,907,072 bytes. The largest
table observed here reaches 370,411 words. The source of the process
peak remains open. The other four controls have no admissions or hits.

## Reproduction

Use the [pinned compiler, Cubical tree, CLI and negative control](../2026_12_18_forwarding_metas/README.md#reproduction).
For the main comparison use base `3fd80ca2c5b67079413b6e0c0cfd6462331b52c9`
and apply only the production changes from `4d8bbda907b56e75d2b8c31ad7ecde3f1a873d56`
to a second copy. The three production files are under
`agda-oxide/semantics/core`. Run each input in base, changed, changed,
base, base, changed order with one worker. After rebasing onto
`521253e92b86679a221ed7a8014aa3b6313f64e6` the instrumented Woset
check still has identical output, root steps and assignment samples.

Use separate trees for diagnostics. Follow the [transport tracing recipe](../2026_12_18_transport_bases/README.md#reproduction)
through the origin counters. Apply [before](before.patch) or
[after](after.patch) to the respective tree. Then apply
`phases.patch` excluding `*unify_spines.ml` and the previous record's
`after.patch` to both. Use the same cut settings as in that record.

- Count `hold41` after admission. The last field is the reachable size
  of the complete new list from `Obj.reachable_words`. The preceding
  four fields give direct environment lengths.
- Count `hit41` by origin. Group `search41` by success and sum the
  next field for probe costs. Read `sum40`, `cost40`, `origin38`,
  `finish38` and `point23` as in the previous recipe.
- For the exploratory runs start from `004300f52c1c4f29a2ea4d13e2bbc3e0f4f9d641`.
  Apply one of the following probes after the origin counters and
  before the phase patches. They preserve the tail-first order of
  this two-field comparison on the tested inputs.
- [Fields](fields.patch) emits `field41` for costs from 16,384 steps.
  Group the two visits by origin and pre-comparison fuel. Sum field
  10 including the tag for the exclusive cost. [Siblings](siblings.patch)
  emits two consecutive `graph41` rows per sampled comparison.
  Compare the size of the first operand field to the combined size
  in column five, summing both rows.
- [Individual](individual.patch) replaces the pair queue with a field
  queue. Set capacity to 32 or 64. For plain counters apply it alone.
  [Partial](partial.patch) probes fields independently in a paired
  queue. Group `part41` by origin and initial fuel and check the two
  hit flags.
- [Distances](distances.patch) uses 64 entries and a per-field limit
  of 256 for the relaxed trial. Set `SIZE41=1`. Push `add41` at the
  front, drop the last record above capacity and clear at `end41`.
  The fifth number of `hit41` indexes this list starting at one.
  Group by the largest of the four direct environment lengths.
- To reproduce the mixed-prefix trial on the changed implementation,
  retain each old entry only while its new zero-based position is
  below both its own window and the incoming window and the context
  matches. Stop at the first failure. Vary the compact threshold
  between 22 and 24.
