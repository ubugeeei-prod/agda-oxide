# Comparing copied closures in Cubical Woset Simulation

[Decision 2457](../../../decisions/2457_copied_bodies.md) covers the
conversion rule and the boundary on retaining equality. A Glue image
is one application of a partial element to erased evidence during
face comparison. There can be several images per comparison.

## Same observable prefix

Stop on return of image 2,492 at origin 15,690. Each side is a
fresh release process. Instructions and cumulative allocation
include imports, logging and exit. Module steps exclude imports.

| Measure | Stock | Kept | Change |
| --- | ---: | ---: | ---: |
| Module steps | 905,048,528 | 636,399,954 | −29.683% |
| Steps inside images | 42,405,885 | 42,742,220 | +0.793% |
| Retired instructions | 1,294,938,232,530 | 1,174,674,402,122 | −9.287% |
| Allocated bytes | 207,366,617,712 | 176,285,107,840 | −14.989% |
| Peak RSS in bytes | 1,028,947,968 | 1,010,892,800 | −1.755% |

Between returns 1,108 and 2,492 the cost falls from 222,516,210
to 61,571,301 steps (−72.330%). For each [transition](transitions.csv)
from the last left equivalence (E) of a comparison to the first right
side (R) of the next, subtract the entry fuel of R from the preceding
return fuel. For bytes subtract the allocated total at E and the cost
of R from the allocated total at R. This includes trace output.
The 173 gaps fall from 176,636,432 to 32,410,268 steps (−81.651%)
and from 18,391,961,592 to 1,613,072,528 bytes (−91.229%).
Each of those first R images still takes 34 steps.

## Equal step budget

At 1,400,000,000 steps, prior completes 5,528 images and budget
completes **19,728 (3.57 times as many)**. At return 5,528 the
remaining fuel is 353,933 versus 627,794,516. Both exhaust the
budget at origin 15,690 with 65,569 solves, 69,965 metas and eight
pending constraints. Neither hits the quotation cap. **Woset remains
incomplete.** Return count measures progress in this region only.

With the longer trace, process instructions increase 5.492%,
allocation falls 6.980% and peak RSS rises 5.442%. Without any
instrumentation both runs exit 3 with identical resource diagnostics
and standard output. The plain processes use 5.423% more instructions
and 5.773% more peak RSS after the change. These processes run until
exhaustion. They do different amounts of semantic work. Peak RSS
varies across single observations, including runs with identical
step counts.

The common prefix agrees at every return on comparison number,
slot, level, face map, depth, solver state and rolling digest of
input and result hashes. This covers 2,492 returns in the first
pair and 5,528 in the second. All 280 sampled assignments agree
on non-cost fields across the trials. Hashes may collide and the
checks cover only a prefix. See [runs](runs.csv),
[image samples](images.csv) and [assignment samples](assignments.csv).
The map column uses bars between entries. Image and fuel totals end
at the last return. Blank process counters were not collected.
The two plain rows have no observations.

## Exclusive steps

[Before](before.csv) and [after](after.csv) are separate diagnostic
runs. On each entry and exit, including exceptions, charge the fuel
difference to the innermost active label in each category. Stop the
clock inside an image. The sum equals the full gap at every boundary.
Both diagnostics preserve their respective ordinary trace and fuel
at every return. Exclude process counters from these probes.

| Steps in the 173 gaps | Stock | Kept |
| --- | ---: | ---: |
| Apply the filler at zero | 1,369,322 | 87,194 |
| Apply the base at that point | 0 | 0 |
| Transport the result | 172,082 | 11,816 |
| Other work opening two lambda bodies | 112,712,934 | 10,887,129 |
| Compare captured graphs, including code | 3,072,812 | 18,064,772 |
| Remaining spine work | 59,309,282 | 3,359,357 |
| Total | 176,636,432 | 32,410,268 |

Zero means no separately charged evaluator step. It says nothing
about process instructions. Decode the mask from low to high.
Bits 0–2 select a reused filler start (1), base application (2),
result transport (3) or ordinary filler start (4). Bits 3–5 select
right or left lambda opening (1 or 2), record forcing (3) or
capture matching (4). Bits 6–7 select general spine (1), transport
spine (2) or stuck comparison (3). Zero in each group is unlabelled.
Use the first nonzero group in that order for the table. All measured
function operations here occur within lambda openings. The two
lambda openings together cost 114,254,338 steps before the change.

The [closure census](closures.csv) samples all 6,423,332 pairs of
openings in these gaps, including calls spending zero steps.
Of the opening steps, 34,836,900 belong to Read (0) and 79,417,438
to Inspect (2). None belong to Solve (1). Only 14,769,726 steps
have identical body objects. Neither identical environment lists nor
the simple test of identical code and matching live rigid, global
or physically shared values cover any positive cost. This motivated
structural comparison inside the capture graph. The 16,384 counters
group by truncated body hashes and mode. The last columns give the
first key in a bucket. Explicit collisions with another key account
for 620 steps. Matching hashes alone establish no equality.

## Alternatives

The following rows use the same image cut and match all 2,492
observations. See the trial patches for the precise guards.

| Variant | Module steps | Allocated bytes |
| --- | ---: | ---: |
| [Graph](graph.patch) | 637,002,652 | 176,052,777,152 |
| [Binding](binding.patch) | 637,002,652 | 176,207,138,528 |
| [Cells](cells.patch) | 637,121,090 | 176,051,775,072 |
| [Outer](outer.patch) | 882,079,906 | 203,634,565,176 |
| [Small](small.patch) | 1,121,456,344 | 203,783,152,464 |
| [Callback](callback.patch) | 637,002,652 | 177,494,155,520 |
| [Repay](repay.patch) | 636,350,235 | 177,827,955,296 |
| [Borrow](borrow.patch) | 637,002,652 | 175,956,897,536 |
| [Adaptive](adaptive.patch) | 636,399,954 | 176,285,107,848 |

- Graph compares nested code with a 4,096-tick ceiling. Apply each
  of binding, cells, outer and small independently on top of graph.
  Matching distinct binder objects saves no steps. Comparing the
  environment first spends slightly more. Comparing only outer bodies
  raises the cost of the 173 transitions to 182,209,104. A 256-tick
  ceiling regularly pays for a partial match and then the full walk.
- Callback factors out the syntax test. Apply repay or borrow
  independently on callback. Repay extends the retry delay after all
  costly misses. Borrow lends the syntax comparator locally, saving
  1,537,257,984 allocated bytes. Apply adaptive on borrow to extend
  the delay only where copied bodies are eligible. Kept uses the
  same policy with the guards factored into the shared module.
  Compared with borrow, kept spends 602,698 fewer steps, 1,308,580,775
  more instructions and 328,210,304 more bytes. Prefer the bound on
  repeated expensive failures. With a fixed delay the callback budget
  run (fixed) reaches 19,760 returns, 32 more than budget.
- The separate [stamp trial](stamp.patch) enabled completed lambda
  inspections after a solve using the inspection's own solution
  stamps. The trace differs at return 145 (level 23 versus 24).
  A skipped nested comparison can change image numbering. Exclude
  this trial from same-work comparisons.

## Completed controls

All 30 uninstrumented checks exit zero with byte-identical standard
output for each root. Compare independent medians of three [samples](controls.csv)
per build and root. Small variations can include code layout effects.

| Key | Root under Cubical | Instructions | Peak RSS |
| --- | --- | ---: | ---: |
| hex | HITs/SmashProduct/Hexagon | −0.015% | −1.151% |
| sn | HITs/Sn/Multiplication | +0.171% | −1.484% |
| nat | Data/Nat/Root | −0.006% | +0.072% |
| join | HITs/Join/Properties | −0.413% | −3.756% |
| poly | Algebra/Polynomials/UnivariateList/Base | −0.046% | −0.324% |

## Reproduction

Use pinned OxCaml 5.4.0+ox on macOS arm64 and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` as `UPSTREAM`.
Use a fresh tree per variant. Stock is
`cf13557bc13cbc64f17185264f2ae65b0befe748` and kept is
`ccf5e87e41534e1a24b852d69b5503517d8703b6`.

1. For trace runs apply [assignment logging](../2026_12_17_woset_handlers/probe.patch),
   [observation](../2026_12_18_glue_readback/observe.patch),
   [return](../2026_12_18_glue_readback/after.patch) and
   [dense logging](../2026_12_18_level_visits/dense.patch) in order.
   Apply the trial patches above on instrumented stock as indicated.
2. For the diagnostic runs apply [phases](phases.patch) followed by
   [before](before.patch) on stock or [after](after.patch) on kept.
   Optionally apply [census](census.patch) on top of before. Count
   changes of comparison number in rows 1,109–2,492. In this trace
   they are exactly the entries after multiples of eight.
3. For prior add [extended logging](../2026_12_18_record_openings/extended.patch)
   on stock and set `READ28=8192`. For fixed and budget add
   [wide logging](wide.patch) on callback and kept respectively
   and use `READ28=32768`. All stop before the configured image cut.
4. Use the following command for the stock and kept trace pair.
   Woset exits 3 at the explicit cut or on fuel exhaustion.

```sh
dune build --root . --profile release -j 5 agda-oxide/bin/ag2o.exe
READ28=2492 SOLVE23=65586 /usr/bin/time -lp \
  _build/default/agda-oxide/bin/ag2o.exe check --jobs 1 \
  --eval-mode native --diagnostics compact --max-steps 1400000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

For plain Woset and the controls omit all patches and probe variables.
For the controls replace the module path with the root above followed
by `.agda` and use 100,000,000 steps. Base is plain stock and checked
is plain kept.
