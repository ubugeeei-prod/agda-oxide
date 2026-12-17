# Reuse completed bounds inside a transport after a solve

[Decision 2435](../../../decisions/2435_line_components.md) covers
the scope and guards. The [Glue readback study](../2026_12_18_glue_readback/README.md)
sampled free-level walks between successive argument images. Here
an image is one Glue argument at one face, after application to
erased evidence. Count completed images at origin 15,690 from solve
64,000 on. The matched stops are at solve 65,585.

## Equal progress in Woset Simulation

Use the same instrumented release builds, one process per observation.
Module steps measure the check itself. Process instructions, cumulative
allocation and peak resident size include imports, probes and exit.
[All process counters](runs.csv) include the less favorable results.

| At image 180 | Stock | Line | Change |
| --- | ---: | ---: | ---: |
| Steps between images 24 and 25 | 279,485,213 | 16,720,070 | −94.02% |
| Steps between images 56 and 57 | 20,520,865 | 19,725,055 | −3.88% |
| Steps in the images themselves | 41,661,535 | 26,104,350 | −37.34% |
| Steps from module entry | 878,527,138 | 589,952,513 | −32.85% |
| Process instructions | 1,357,565,033,362 | 1,173,207,252,913 | −13.58% |
| Allocated bytes | 176,996,812,504 | 176,945,609,320 | −0.03% |
| Peak RSS in bytes | 1,294,712,832 | 1,280,819,200 | −1.07% |

| At image 1,108 | Stock | Line | Change |
| --- | ---: | ---: | ---: |
| Steps from module entry | 1,214,379,655 | 897,728,459 | −26.08% |
| Process instructions | 1,502,152,462,806 | 1,303,652,718,682 | −13.21% |
| Allocated bytes | 216,684,925,440 | 216,700,754,016 | +0.007% |
| Peak RSS in bytes | 1,415,839,744 | 1,428,684,800 | +0.91% |

Gaps exclude both bounding images. The [image extract](images.csv)
records the remaining fuel on entry and exit. At the two matched
stops all 100 and 333 reported image records respectively agreed
on the non-cost fields. These include a rolling digest over intervening
images, input and result hashes, comparison, argument, map, level,
depth and solution state. All 296 assignment samples agreed through
each stop. See the [assignment extract](assignments.csv). Hashes can
collide. These are progress checks. Simulation remains incomplete.

A fixed 900 million steps takes stock through at least image 196 and
line through at least 1,108. The probe prints the first 72 and then
samples by cost, interval and requested stop. Neither reaches assignment
65,586. At that budget the line build allocates 37.13 GB more and peak
RSS rises 11.15% as it advances further. Comparing equal progress
shows the change saves traversal work while leaving most allocation
in place.

## Which inputs repeat?

The [identity probe](profile.patch) runs separately on stock. It covers
outermost record openings and short component walks after a solve has
disabled the enclosing table and the capture warmup has ended. The
[scope counts](scopes.csv) and [cumulative counters](overlap.csv)
refer to a single evaluator generation and a fixed solve and retraction
count. The probe does not change steps at the recorded stops.

Subtract the snapshot at image 24 from that at image 25. This interval
**includes** image 25. All observed queries use unique inference.

| Current query | Queries | Steps | Same root previously completed by the other query | Steps in those root matches | Overlap with the other query inside one transport |
| --- | ---: | ---: | ---: | ---: | ---: |
| Open a record line | 401,271 | 148,618,254 | 0 | 0 | 93,447,670 |
| Check a component | 38,286 | 125,439,495 | 36 | 72 | 124,258,298 |

Only 4,750 component checks cost at least 64 steps. They cost
125,253,735 steps in total. In the interval ending at image 57,
starting after 56, only two out of 1,881,653 such checks cost at
least 64 steps. Keep the early exit on a live level there.

For each query kind the diagnostic holds 8,192 root slots and
65,536 subtree slots. A hash selects one slot. Require physical
identity, matching state and a prior query. Count completed subtree
visits costing at least 64 steps. Keep the outermost match on a path
and subtract one visit for the lookup. A match within a line also
requires the same outer transport or projection. Replacements can
lose matches. A previous visit need not have computed an independent
maximum. This estimates overlap, not actual savings. Same-kind and
cross-kind totals can overlap and must not be added.

In the CSV, kinds 0 and 1 are opening and component checks. Kinds
2–3 and 4–5 repeat that order for marked and lossy calls. A zero
count there says nothing about operations outside the probe's guards.
An abort records a component witness. The `large` columns use the
64-step threshold. `inside` includes matches across transports.
`within_line` restricts them to one. The last two columns count
queries with a cross-kind subtree match, first excluding and then
including early exits.

## Scope and stopping rule

| Variant at image 180 | Module steps | Gap after 56 | Process instructions |
| --- | ---: | ---: | ---: |
| Stock | 878,527,138 | 20,520,865 | 1,357,565,033,362 |
| Fresh table with full walks | 593,432,014 | 23,898,705 | 1,174,208,703,248 |
| Short walks in all eligible modes | 589,952,513 | 19,725,055 | 1,173,480,716,815 |
| Line, retained | 589,952,513 | 19,725,055 | 1,173,207,252,913 |
| Extend line to lambda comparison | 585,367,797 | 16,316,431 | 1,174,064,023,024 |

The fresh table alone turns private tests back into full searches.
Short walks check cached bounds as well as live variables. Restrict
the change to unique inference since widening it buys no additional
steps here. Extending the lifetime to the lambda comparison saves a
further 4,584,716 steps and 31.9 MB allocated, with slightly more
instructions in this sample. Prefer the transport lifetime. It
retains no keys across sibling comparisons.

## Completed controls

Run uninstrumented executables three times per root with one job and
a 100 million step limit. All 30 checks exit successfully and produce
byte-identical standard output per root. Use medians of the [raw
observations](controls.csv). Small changes need replication.

| Root relative to Cubical | Code | Base instructions | Kept instructions | Instruction change | Peak RSS change |
| --- | --- | ---: | ---: | ---: | ---: |
| HITs/SmashProduct/Hexagon | hex | 80,770,900,566 | 80,670,577,346 | −0.12% | +0.94% |
| HITs/Sn/Multiplication | sn | 53,922,942,086 | 53,825,362,878 | −0.18% | −0.36% |
| Data/Nat/Root | nat | 18,956,895,316 | 18,925,875,108 | −0.16% | +0.43% |
| HITs/Join/Properties | join | 39,775,496,755 | 39,885,675,638 | +0.28% | −2.22% |
| Algebra/Polynomials/UnivariateList/Base | poly | 188,719,106,699 | 188,548,842,757 | −0.09% | +0.49% |

## What remains

Line at 1.4 billion steps still ends at origin 15,690 with 65,585
assignments, 69,981 metas and eight pending constraints. Compare
image 1,108 with the last reported image, 2,492. The 1,384 additional
images account for 63,697,490 of 500,849,714 steps (12.72%) and
8,218,652,304 of 64,973,500,968 allocated bytes (12.65%). The totals
include unreported images. Of 347 printed records in this interval,
182 cost 183,710 steps and 164 cost 184,064. Both groups are the
equivalence arguments at negative endpoints. The probe favors
expensive images. Equal cost need not imply equal input or result.

In a separate run, [sample the stack](late.patch) on single-step
charges at multiples of 2,097,152 remaining steps in this interval.
The 680 non-cost image records and all their exit step counts agree
with line1400. [All 218 samples](stacks.csv) contain lambda comparison
frames. The stack is capped at 256 frames. Bulk charges can skip
sample points. These counts locate possible work, not precise shares.

Of 192 samples with no image hook on the stack, 112 have a bound
walk as the innermost caller of the charge. Of these, 71 have a
record opening as the nearest enclosing bound caller and 41 a
component check. In 27 of the latter the next frame is the component
check itself. Separately, 26 samples are in the graph matcher and
24 in unification. The other 26 samples have an image hook. The
next measurement should separate root visits, hits and fresh descents
within these repeated comparisons.

## Reproduction

Use OxCaml 5.4.0+ox on macOS arm64. Set `UPSTREAM` to Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. Start each experiment at
`73f9069b757870f77ec19a93ab32496b49b6898e`. Base and stock use that
tree. Kept and line add the production change to `eval_limits.ml`
in this decision. Use base and kept without probes for the controls.

For Woset add the [assignment and budget markers](../2026_12_17_woset_handlers/probe.patch),
[image hook](../2026_12_18_glue_readback/observe.patch) and
[Glue instrumentation](../2026_12_18_glue_readback/after.patch) in
that order. Use a separate copy for each of these additional patches.

| Run | Starting point | Additional patch |
| --- | --- | --- |
| overlap | Stock | [Identity probe](profile.patch) |
| freshcost180 | Line | [Full walks](fresh.patch) |
| short180 | Line | [Short walks beyond unique inference](short.patch) |
| wide180 | Line | [Lambda scope](wide.patch) |
| late | Line | [Stack sampling](late.patch) |

```sh
dune build --root . --profile release -j 5 agda-oxide/bin/ag2o.exe
READ28=180 SOLVE23=65586 /usr/bin/time -lp _build/default/agda-oxide/bin/ag2o.exe check \
  --jobs 1 --eval-mode native --diagnostics compact --max-steps 900000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

Use the command above for suffix `180` and for `overlap`. For suffix
`next` set `READ28=0`. For `1108` use `READ28=1108` and 1,400,000,000
steps. For `line1400` and `late` use that larger budget with `READ28=0`.
Omit the process timer for overlap and late. All Woset checks exit 3.
The probes request the same exit on a matched stop as the ordinary
step limit. No run reached the safety stop at 1,048,576 visits to one
quotation. Empty cells in the process table indicate unmeasured values.
Neither diagnostic run contributes performance estimates.
