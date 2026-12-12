# Sharing in Cubical evaluation

Measure each change on the same afed6a55 source base in order, including
the optimized core and its elaboration entry points from each step.
Concurrent elaborator changes are excluded. The CLI meter is identical
in all builds. Use OxCaml 5.4.0+ox, release profile, macOS arm64,
one worker and one fresh process per check including imports.
Alternate binary and workload order. Wall times are separate medians.
Changes are median within-round ratios. Record regressions as well
as improvements. Short samples do not resolve small timing differences.

Use the two CLI changes from [the meter](../2026_12_13_evaluator_demand/measurement.patch)
and the [driver](compare.patch) in a disposable checkout. Build each
variant with `dune build --profile release agda-oxide/bin/agx.exe` and
save it under `$D/NAME.exe`. Use the pinned fixtures. For the separate
upstream controls set `UPSTREAM` to Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f. Copy its cubical.agda-lib
to `$D/inputs/`, its AbGroup.Base through line 220 to
`$D/inputs/Cubical/Algebra/AbGroup/Base.agda` and the two-binding
[second projection probe](../2026_12_13_cubical_expansion/drivers.patch)
to `$D/inputs/Second.agda`. The original [profile](../2026_12_13_cubical_expansion/README.md)
explains these controls. Use an existing scratch directory for D.

```sh
ocaml -I +unix unix.cma .tools/compare.ml "$D" "$UPSTREAM" 3 native before line prefix slice subtypes cubes nat
```

## Projected readback

[Three native pairs](lines.csv) compare before with
[recent completed reads](../../../decisions/0983_projected_reads.md) (line).

| Root | Wall seconds | Wall change | Allocated | Steps |
| --- | ---: | ---: | ---: | ---: |
| AbGroup.Base through 220 | 8.994 → 5.067 | −43.84% | −62.79% | 49,354,915 → 9,117,808 |
| Slice.Base | 0.490 → 0.496 | +1.31% | +0.05% | 4,121,424 → 4,121,424 |
| Cubes.Subtypes | 0.273 → 0.279 | +1.57% | +0.01% | 2,650,022 → 2,650,022 |
| Cubes | 0.457 → 0.461 | +0.79% | +0.01% | 3,281,608 → 3,281,608 |
| Data.Nat.Properties | 0.196 → 0.192 | −3.13% | unchanged | 444,623 → 444,623 |

The full upstream AbGroup.Base still reached the default checking
limit, exiting 3. One line sample spent 11.72 CPU seconds and allocated
38,664,610,968 bytes to exhaustion. It may reach a different point.

## Operand bounds

[Four native pairs](bounds_kept.csv) compare line to
[the scoped bound table](../../../decisions/0984_operand_bounds.md)
(stable). Reuse one opened record within a single operand evaluation
and share completed subtree bounds across the openings in that scope.

| Root | Wall seconds | Wall change | Allocated | Steps |
| --- | ---: | ---: | ---: | ---: |
| Woset second projection twice | 1.431 → 0.944 | −34.14% | −1.09% | 26,890,870 → 7,873,318 |
| Slice.Base | 0.531 → 0.518 | −2.54% | +0.15% | 4,121,424 → 3,676,054 |
| Cubes.Subtypes | 0.292 → 0.291 | −0.63% | +0.10% | 2,650,022 → 2,567,095 |
| Cubes | 0.493 → 0.484 | −1.99% | +0.09% | 3,281,608 → 3,197,480 |
| Categories.Isomorphism | 0.182 → 0.181 | −0.76% | +0.46% | 1,385,129 → 1,371,971 |
| Data.Nat.Properties | 0.208 → 0.209 | +0.99% | −0.10% | 444,623 → 444,623 |

Using only the existing four record entries in operand evaluation gave
20,392,958 steps on the reduced Woset probe. [Three pairs](opening.csv)
then compared subtree reuse after the first 256 visits of **every**
traversal (bounds, 9,829,970 steps) with immediate reuse once an earlier
traversal activated the table (early, 7,873,318). Stable also checks
for path support before borrowing the evaluation callback.

One full upstream run per variant under `/usr/bin/time -lp` exhausted
100 million steps with exit 3. These are costs to exhaustion. They
cannot establish throughput when different amounts of input are checked.

| Case | Variant | CPU seconds | Allocated bytes | Peak RSS bytes |
| --- | --- | ---: | ---: | ---: |
| Woset.Simulation | line | 4.54 | 8,981,139,520 | 200,048,640 |
| Woset.Simulation | early | 5.13 | 15,815,285,208 | 229,031,936 |
| AbGroup.Base | line | 11.83 | 38,664,610,968 | 2,012,217,344 |
| AbGroup.Base | early | 11.83 | 38,990,355,768 | 1,889,943,552 |

## Sibling faces

[Decision 0985](../../../decisions/0985_face_collisions.md) compares
three ways to reduce work below the first face readback. All trials use
the same checked summaries. The first two use four native pairs.

* [Rotation only](rotation.csv) substitutes the recent table from
  projected reads for the usual table on a shared lambda. Cubes steps
  went from 3,197,480 to 3,063,101. Wall changed by −5.77%.
* [Restricting the capture](restricted.csv) also selects a branch of
  the captured value of a constant lambda with body Var 1 when the
  map fixes its deciding variable. This saved another 140 steps on
  Cubes and 10 on both Slice.Base and Subtypes. Cubes wall rose 1.39%.
  The other dimensions still need the open term.
* [Overflow](overflow.csv) instead keeps all primary slots and rotates
  rejected insertions. At 1,024 buckets with a separate hash it saved
  142,347 steps on Cubes but increased wall by 6.88% and Slice.Base
  allocation by 1.50%. [64 buckets reusing the hash](short_overflow.csv)
  improved Cubes wall by 4.68% against stable but increased Slice.Base
  allocation by 1.67%. Move both overflow operations outside the local
  recursive probe in the kept implementation. These are separate runs.

[Five native pairs](side_table.csv) compare stable to the kept side table.

| Root | Wall seconds | Wall change | Allocated | Steps |
| --- | ---: | ---: | ---: | ---: |
| Cubes | 0.531 → 0.504 | −5.38% | −3.68% | 3,197,480 → 3,057,614 |
| Slice.Base | 0.581 → 0.558 | −0.61% | +216 bytes | 3,676,054 both |
| Cubes.Subtypes | 0.308 → 0.310 | −0.38% | unchanged | 2,567,095 both |
| Categories.Isomorphism | 0.199 → 0.200 | −0.12% | unchanged | 1,371,971 both |
| Data.Nat.Properties | 0.231 → 0.234 | +0.33% | unchanged | 444,623 both |

In a separate metered build, sample fuel in compare_faces at level 8
with eight maps, before and after each read, before applying the proofs
and around the comparison. Switch only the shared read between quote
and quote_faces. The two first reads in fillCube4 took 0 and 404,741
steps before, 0 and 267,972 after (−33.79% on the expensive one).
The other seven maps reused both terms. For each of the eight maps
in both runs, evaluation to the proof functions cost zero additional
steps, the two proof applications together cost 18 and comparison cost 5.

## Argument dependencies

[Five native pairs](masks_kept.csv) compare side with
[the 64-slot mask table](../../../decisions/0987_polarity_scope.md)
(larger). This includes the first analysis, one step per hit and the
cost of discarded results at the end of each scope.

| Root | Wall seconds | Wall change | Allocated | Steps |
| --- | ---: | ---: | ---: | ---: |
| Cubes.Subtypes | 0.285 → 0.201 | −28.40% | −35.49% | 2,567,095 → 1,688,057 |
| Cubes | 0.433 → 0.356 | −17.71% | −28.51% | 3,057,614 → 2,193,303 |
| Slice.Base | 0.485 → 0.485 | +0.12% | +37,120 bytes | 3,676,054 → 3,675,937 |
| Categories.Isomorphism | 0.170 → 0.170 | +0.05% | +0.01% | 1,371,971 → 1,371,854 |
| Data.Nat.Properties | 0.191 → 0.195 | +1.33% | +8 bytes | 444,623 both |
| Woset second projection twice | 0.895 → 0.888 | −0.09% | −0.09% | 7,873,318 → 7,865,504 |

The [16-slot prototype](mask16.csv) reached 2,216,869 steps on
Subtypes and 2,713,366 on Cubes. Its run included +11.86% wall on
Slice and +4.83% on Nat. The [64-slot trial](mask64.csv) also moved
the eligibility match to one pattern on evaluator and definition.
The [256-slot trial](mask256.csv) changed only capacity. It saved
another 24,551 steps on Cubes at +0.15% CPU and none on Subtypes
at +1,024,512 allocated bytes. The earlier locality probe had only
16 slots. Its observed repeat cost was sensitive to collisions.
