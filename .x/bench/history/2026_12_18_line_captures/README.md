# Reusing the fixed part of a dependent pair filler

[Decision 2456](../../../decisions/2456_line_captures.md) explains the
two separate operations, their validity conditions and local proofs.
Count evaluator steps for progress and retired instructions for
process work on a busy machine. A Glue image is one return from
applying a partial element to erased evidence during face comparison.
Several images can belong to the same comparison.

## Cubical Woset Simulation

Use one fresh release process on each side. Stop on the return
of image 2,492 at origin 15,690. Each process includes import,
instrumentation and exit costs. Module steps exclude imports.

| Measure | Stock | Retained | Change |
| --- | ---: | ---: | ---: |
| Module steps | 928,207,007 | 905,048,528 | −2.495% |
| Steps inside images | 42,978,675 | 42,405,885 | −1.333% |
| Retired instructions | 1,304,959,956,766 | 1,295,892,964,383 | −0.695% |
| Allocated bytes | 210,144,498,232 | 207,366,617,712 | −1.322% |
| Peak RSS in bytes | 1,023,672,320 | 1,004,797,952 | −1.844% |

Between returns 1,108 and 2,492, cost falls from 236,816,334
to 222,516,210 steps (−6.038%). Subtract the entry fuel of the next
image from the return fuel of the previous one to measure
[work in the gaps](gaps.csv). The [173 transitions](transitions.csv)
from the left equivalence (E) to the right side (R) of a new
comparison fall from 190,611,662 to 176,636,432 steps (−7.332%).
They still consume 79.38% of the late interval. The first R images
themselves cost 5,882 steps on each side.

### Fixed budget and equivalence checks

At 1,400,000,000 steps the original (prior) completes 5,256 images
and the retained build (remaining) completes **5,528 (+5.175%)**.
Both exhaust fuel at origin 15,690 with 65,569 solves, 69,965
metas and eight pending constraints. **Woset remains incomplete.**
With the longer trace and extra logging the retained process uses
0.033% more instructions, 0.268% fewer allocated bytes and 0.076%
more peak RSS. Peak memory varies in both directions across these
single observations.

All matched runs agree on the first 2,492 images by image
index, comparison number, slot, level, map, depth, solver state and
rolling digest of input and result hashes. The budget runs agree
through the common prefix of 5,256 images. The callback and retained
budget runs agree through 5,528. All 280 sampled assignments agree
on non-cost fields. Hashes can collide. These observations cover
only a prefix of the check.

See [process totals](runs.csv), [image samples](images.csv) and
[assignment samples](assignments.csv). The map field uses vertical
bars between entries. Totals for work inside images stop at the
last return, even on exhaustion.

## Where the bound walks recur

[The preceding profile](../2026_12_18_record_openings/README.md)
identified a body hash for λ i → f (j ∧ i). Replace that hash with
an exact syntax and primitive check. Between returns 1,108 and 2,492,
the [capture probe](captures.csv) sees 418,792 openings spending
18,610,982 steps on bounds. All use a bare rigid outer point.
For 398,155 openings the previous 64 entries include the identical
captured function f at matching solve and retraction counts and an
equal surrounding map. Only 215,488 find the same family object.

| Group | Result and use | Openings | Bound steps | Same f and map | Same family |
| ---: | --- | ---: | ---: | ---: | ---: |
| 21 | Pi with levels, no supplied argument | 176,872 | 9,432,360 | 169,451 | 0 |
| 37 | Pi with levels, applied | 189,056 | 8,659,728 | 189,056 | 189,056 |
| 25 | Global, no supplied argument | 27,256 | 492,248 | 14,040 | 824 |
| 9 | Global, other opening | 25,608 | 26,646 | 25,608 | 25,608 |

Group 21 has frequent reuse of f but a new wrapper at each call.
Its first sample closes a Pi under 17 lambda applications. Counting
applications and binders along the head can establish a delayed
function without instantiating that closure.

Group 37 looks suitable for caching the entire opening. However,
the [context probe](contexts.csv) puts 158,238 applications and
8,544,852 of their bound steps (98.67%) before the current capture
delay expires. On a failed capture comparison,
[the spine checker](../../../../agda-oxide/semantics/core/unify/unify_spines.ml)
sets that delay to 256 steps. An application can be close to the
failure even deep into a long comparison. The four-entry preparation
table uses its own guards and does not change the existing delay.

## Trials against stock

| Trial | Module steps saved | Instructions | Allocation | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| target | 14,632,548 | −0.400% | −0.497% | +1.466% |
| broad | 16,015,221 | −0.306% | −0.544% | +1.221% |
| memo | 51,576 | +0.039% | −0.067% | +0.634% |
| borrow | 14,636,274 | −0.378% | −0.497% | +1.167% |
| rebound | 15,147,493 | −0.319% | −0.492% | −2.225% |
| pair | 6,598,936 | −0.192% | −0.299% | +2.340% |
| direct | 29,423,680 | −0.489% | −0.526% | −0.991% |
| window | 17,936,087 | −0.449% | −0.483% | −6.767% |
| eager | 21,567,178 | −0.564% | −0.759% | −0.367% |
| fused | 21,770,719 | −0.545% | −0.777% | +1.047% |
| plan | 21,770,719 | −0.511% | −0.775% | +0.355% |
| independent | 22,986,653 | −0.765% | −1.297% | −1.245% |
| prepared | 23,158,479 | −0.806% | −1.323% | −0.632% |
| callback | 23,158,479 | −0.769% | −0.688% | −2.313% |
| retained | 23,158,479 | −0.695% | −1.322% | −1.844% |

The patches below describe the variants in order. Start each chain
from the instrumented stock build unless specified otherwise.

- [Target](target.patch) delays the Pi of a pair filler. [Broad](broad.patch)
  also inspects other lambda heads and up to 32 outer variables.
  Broad saves more steps but pays more instructions.
- [Memo](memo.patch) caches an opened Pi by family identity after
  the capture delay. Apply [pair](pair.patch) on memo to compare
  f, outer level and operator. Add [eager](eager.patch) to probe
  after a solve without the capture delay. Then [fused](fused.patch)
  also delays the first opening.
- Independently add [borrow](borrow.patch), [window](window.patch)
  or [rebound](rebound.patch) to target. Borrow consults the existing
  full table early. Window separates the initial 4,096-step wait for
  the bound walkers from capture retries. Rebound keeps a previous
  opening bound with its point and f. [Direct](direct.patch) on
  rebound removes the capture delay from that lookup. Direct saves
  the most steps but saves fewer process instructions and fewer bytes
  than the retained implementation.
- Add [plan](plan.patch) to fused to keep a template when the result
  reads the argument. There is no step improvement. Apply
  [independent](independent.patch) on plan to reuse the part whose
  result ignores the argument. This avoids repeated quotation of
  the same result. The probes for these alternatives are specific
  to this workload.
- [Prepared](prepared.patch) starts from stock. Keep the independent
  lines alone without retaining the intermediate Pi. The production
  version also waits for successful application before publishing,
  checks solution state again and shares the filler constructor.
  It spends 1,446,809,014 more instructions than this prototype.
- [Callback](callback.patch) is against the retained implementation.
  Passing the slow opening as a local callback costs 1,332,638,272
  more allocated bytes at the same step count. The retained selector
  returns an unboxed pair with a compiler-checked zero allocation
  contract. It spends 965,156,386 more instructions than callback.
  Prefer the lower allocation at both cuts while preserving the
  instruction saving against stock. These differences include
  process variation and code layout.

## Completed controls

All 30 clean processes exit zero with byte-identical standard
output per root. Compare separate medians of three [samples](controls.csv)
per root and build. The small increases on all five roots give
no evidence of an instruction improvement outside Woset.

| Key | Root under Cubical | Instructions | Peak RSS |
| --- | --- | ---: | ---: |
| hex | HITs/SmashProduct/Hexagon | +0.009% | −0.171% |
| sn | HITs/Sn/Multiplication | +0.034% | +0.799% |
| nat | Data/Nat/Root | <0.001% | +0.135% |
| join | HITs/Join/Properties | +0.054% | −0.058% |
| poly | Algebra/Polynomials/UnivariateList/Base | +0.030% | −0.206% |

## Reproduction

Use pinned OxCaml 5.4.0+ox on macOS arm64 and Cubical
`f92da774dd687f717fd0db4e095768e1b73c7a8f` as `UPSTREAM`.
Use a fresh tree for each variant.

- Stock and base use `8967370b858e6e386037ece414f8c0a982e0354c`.
  Retained and checked use the evaluator changes through
  `9e8946e84dd3b01b719507d4dfe93332524603f5`.
- For Woset apply [assignment logging](../2026_12_17_woset_handlers/probe.patch),
  [observation](../2026_12_18_glue_readback/observe.patch),
  [return](../2026_12_18_glue_readback/after.patch) and
  [dense logging](../2026_12_18_level_visits/dense.patch)
  in order. Apply any further trial patches as described above.

```sh
dune build --root . --profile release -j 5 agda-oxide/bin/ag2o.exe
READ28=2492 SOLVE23=65586 /usr/bin/time -lp \
  _build/default/agda-oxide/bin/ag2o.exe check --jobs 1 \
  --eval-mode native --diagnostics compact --max-steps 1400000000 \
  --include "$UPSTREAM" "$UPSTREAM/Cubical/Relation/Binary/Order/Woset/Simulation.agda"
```

- For prior, callbackBudget and remaining add
  [extended logging](../2026_12_18_record_openings/extended.patch)
  on stock, callback and retained respectively, and set `READ28=8192`.
  Woset exits 3 at the image cut or the fuel limit. No quotation cap
  fires.
- For controls use base and checked without probes or probe variables.
  Substitute the indicated root and append `.agda`. Use 100,000,000
  steps.
- For the diagnostic runs only, omit the timing wrapper. Add
  [trace](trace.patch) after dense logging on stock. The other run
  adds [context](context.patch) on top of trace. Both agree with
  stock on every image state, digest and return fuel and on all
  non-cost assignment samples. Exclude their process counters.

### Reading the probes

In both tables the group includes 16 times the transport context
(0 outside, 1 without a supplied argument, 2 with one). In the
capture table add four times the line kind (0 Pi without levels,
1 Pi with levels, 2 global, 3 other) and the shape of f (0 lambda
over Pi, 1 lambda over application, 2 other lambda, 3 other).
In the context table add 8 for line reading, 4 for endpoint reading,
2 for demand enabled and 1 for a changed solve count with the
capture delay expired.

The ring checks the last 64 completed openings of the selected shape.
The map labels the surrounding Glue walk. An empty list can also
mean no active walk. The same-point, family and bound columns each
require a preceding match on f, solution stamps and map. The bound
column compares the numeric result. The final three columns count
matches on f, stamps and map within one, four and sixteen entries.
The production lookup uses none of these logs.
