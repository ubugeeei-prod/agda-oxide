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
