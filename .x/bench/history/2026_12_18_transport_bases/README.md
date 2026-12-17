# Inspecting transport bases in Cubical Woset Simulation

[Decision 2461](../../../decisions/2461_transport_bases.md) describes
the scope and guards. Both builds check all 288 definitions of
[Simulation.agda](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Relation/Binary/Order/Woset/Simulation.agda).
Steps exclude imports. Plain native processes include imports and
shutdown. The [process counters](woset.csv) are independent medians
of three fresh runs per build.

| Metric | Path retries | Transport bases | Change |
| --- | ---: | ---: | ---: |
| Root steps | 298,700,533 | 202,853,563 | −32.09% |
| Instructions retired | 641,743,528,858 | 434,831,679,474 | −32.24% |
| Peak RSS in bytes | 845,152,256 | 926,105,600 | +9.58% |
| Diagnostic allocated bytes | 95,866,962,080 | 61,124,087,296 | −36.24% |
| Steps at line 676 | 125,308,506 | 79,791,031 | −36.32% |
| Steps at line 684 | 128,049,048 | 80,321,900 | −37.27% |

Allocation includes the common diagnostics. Allocating less over the
whole process still leaves a higher peak. All 284 assignment samples
match outside the cost fields. Both runs finish with 65,573 assignments,
69,968 metas and 4,333 retractions. Reference, cached, projection and
native evaluation return byte-identical success. Native succeeds with
202,853,563 steps and reports a resource error with one fewer. The
100,000,000 default remains below the cost of this check.
[The invalid final proof](../2026_12_18_forwarding_metas/README.md#completed-check)
fails at 934:27 in both Agda 2.8.0 and the changed native executable.

## Where the work went

The two calls to `≺RespectsEquiv` initially cost 253,357,554 steps.
Summing inclusive costs would assign 293,797,961 steps to just the
unprojected transport base inspections. A base can contain another
transport, composition or face comparison. Charge nested work once
to the innermost [observed operation](phases.csv).

| At both origins | Before | After |
| --- | ---: | ---: |
| Base inspections | 4,560,038 | 2,395,051 |
| Exclusive base steps | 138,608,843 | 68,232,241 |
| Inspections with ≥100,000 exclusive steps | 911 | 401 |
| Exclusive steps in those inspections | 130,266,526 | 58,611,501 |
| Family conversions in inspections | 30,710,281 | 19,325,576 |
| Restricting face operands | 19,992,388 | 19,936,864 |
| All observed exclusive steps | 247,389,975 | 154,173,298 |

The two origins now cost 160,112,931 steps including unobserved work.
A remaining 58,611,501 steps in 401 inspections represent 28.89% of
the whole root. The counts include first visits and comparisons that
cannot be safely reused.

## Choosing what to keep

Broadening copied-body comparison to the entry solution state and
allowing small naturals in direct capture probes raised the root cost
to 323,282,505 steps. A separate 32-entry table of identical pairs of
partial application spines in one inspection saved only 92,848 steps.
Both experiments kept the original assignment sequence.

A first constructor-base trial restricted to one conversion used
223,018,179 steps. Letting separate inspections share reads in one
retry pass used 205,841,654. Admitting definition heads too at
16,384 steps with 32 entries used 208,647,903 steps. It logged
517,734 misses or admissions. These exploratory trials preceded
the final context checks and failed-probe budget.

With the complete state checks, a per-search limit of 8,192 and
an admission floor of 65,536, varying the FIFO capacity gave
the following results before filtering field environments. The
process columns for these pilots each use a single plain run.

| Entries | Admissions | Hits | Root steps | Instructions | Peak RSS in bytes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 522 | 481 | 210,689,327 | 452,917,747,527 | 1,002,061,824 |
| 32 | 420 | 575 | 191,363,573 | 412,118,430,802 | 1,084,145,664 |
| 64 | 412 | 582 | 190,041,693 | 409,142,628,116 | 1,124,204,544 |
| 128 | 386 | 606 | 185,187,279 | | |
| 32 with field limit | 312 | 518 | 202,853,563 | 434,831,679,474 | 926,105,600 |

The last row uses the three-run medians. The 32-entry trial also
used 1,040,826,368 peak bytes with private capture scratch per
lookup. Restricting the table to an individual retry gave 976,879,616
bytes at 16 entries and 995,950,592 at eight. A cost ceiling of
196,608 with 32 entries reached 907,919,360 bytes but required
442,357,535,416 instructions.

### Reachable graphs

The [size probe](sizes.csv) covers the 158 admissions at token
11,452 and assignment count 64,654 in the unfiltered 32-entry run.
Count the words reachable from each original operand separately.
The sum can include shared objects multiple times. It estimates
exposure to large graphs, without measuring additional live memory.

| Sum of reachable words | Entries | Sum over entries | Declined by field limit |
| --- | ---: | ---: | ---: |
| Up to 200,000 | 119 | 12,655,482 | 2 |
| Over 200,000 | 39 | 24,880,535 | 38 |

The large entries cluster during an expensive retry. Checking at most
16 environment cells per lambda or Pi field avoids 38 of them without
walking their graphs. The production admission test inspects four
immediate fields only. The size threshold and source locations appear
solely in the analysis.

The selected build spends 2,074,086 steps on 518 hits including one
tick per hit, and 455,741 on 736 misses with positive cost. All
2,529,827 steps are included in the measured root total. The longest
search spends 8,192 steps. Of the hits, 504 occur at the two studied
origins.

## Controls

Use [the same five Cubical roots](../2026_12_18_forwarding_metas/README.md#completed-controls)
and [three fresh processes per root and build](controls.csv). All 30
processes succeed with identical output for each root. The five step
counts stay unchanged. No new admission or positive-cost search is
observed. The sum of instruction medians increases 0.101% from
381,702,050,696 to 382,087,258,211.

| Root | Steps | Instructions | Peak RSS |
| --- | ---: | ---: | ---: |
| hex | 7,236,408 | +0.198% | −0.119% |
| sn | 2,515,940 | +0.166% | −1.010% |
| nat | 4,638,570 | +0.240% | +0.247% |
| join | 122,508 | −0.387% | −4.012% |
| poly | 33,243 | +0.131% | −0.564% |

## Reproduction

Use the [pinned toolchain, Cubical revision, plain command and negative control](../2026_12_18_forwarding_metas/README.md#reproduction)
on macOS arm64 with one worker. Base is
`2da7b66f71d3fc90044ce87b3ac7c94415b2c10c` and checked is
`5c1417ce2b8cedb65e7ee3dc286e1c44c48c1490`. The root budget is 1.4 billion
and each control has 100 million steps. Use fresh release builds for
plain counters. The run order for Woset was base, checked, checked,
base, base, checked.

For diagnostics use separate trees. Apply the five patches through
wide logging in the linked recipe and then
[the origin counters](../2026_12_18_forwarding_metas/origins.patch).
Set `SOLVE23=65586 READ28=32768` for Woset, or `SOLVE23=0` for controls.
Compare the first eight fields after `point23` and read `finish38`,
`origin38` and `alloc23` before adding other instrumentation.

- Add [phase counters](phases.patch) to traced base. For traced
  checked, exclude `*unify_spines.ml` from that patch and apply
  [the moved transport counters](after.patch). In `sum40`, sum counts
  and costs by operation and key over the two tokens and take the
  maximum peak. Transport keys are ten times the projection count
  plus 0 for solving, 1 for reading or 2 for inspection. Restriction
  keys distinguish original (0) and selected (1) branches. Filter
  `cost40` on operation `base`, key 2 and field 16 at least 100,000
  including the tag in field numbering.
- On a fresh traced checked tree apply [search counters](search.patch).
  `search40` records only positive-cost searches. Count `keep40` for
  admissions. For the unfiltered variants remove the four `compact`
  checks and set the capacity before compiling.
- Independently apply [the size probe](sizes.patch) to traced checked.
  It removes the field guard. Keep the numeric fields from `size40`
  for the CSV. The diagnostic uses `Obj.reachable_words` and is
  unsuitable for measuring production allocation or process peaks.
