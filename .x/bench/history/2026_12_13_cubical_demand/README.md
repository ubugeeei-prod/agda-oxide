# Cubical evaluator demand

Build with OxCaml 5.4.0+ox in the release profile. The samples use
macOS arm64 and the pinned Cubical v0.9 and standard library fixtures.
Apply the two CLI changes from [measurement.patch](../2026_12_13_evaluator_demand/measurement.patch)
to each source revision. Save each executable under its variant name.
Apply the [replay driver](cubical.patch) in the measurement checkout.
It lives under `.tools` because it requires the temporary CLI counters.
The [implementation audit](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49017632310)
still covers every checked-in implementation.

```sh
dune build --profile release agda-oxide/bin/agx.exe
git apply .x/bench/history/2026_12_13_cubical_demand/cubical.patch
ocaml -I +unix unix.cma .tools/cubical.ml 3 native /path/to/before.exe /path/to/after.exe
```

Each sample checks the full root and its imports in a fresh process with
one worker. Check status, path and declaration count, discard the first
pair and alternate the order of binaries and modules. Times are separate
medians. Changes are medians of within-round ratios. Steps are the
difference from 100,000,000. Allocation is cumulative. These short runs
locate changes in work and are inconclusive for small timing differences.

## Face substitution

[Three native pairs](faces.csv) compare 4dfd2449 (cube_base) with
[local readback reuse and branch selection](../../../decisions/0960_face_operands.md)
on that base (faces), before integrating the concurrent elaborator changes.

| Module | Wall seconds | Wall change | Allocated | Steps |
| --- | ---: | ---: | ---: | ---: |
| Foundations.Cubes | 1.742 → 0.603 | −65.38% | −45.19% | 8,962,386 → 5,446,037 |
| Foundations.Cubes.Subtypes | 0.445 → 0.423 | −4.69% | −6.48% | 5,256,841 → 4,866,795 |
| Categories.Constructions.Slice.Base | 0.737 → 0.630 | −14.81% | −19.70% | 13,663,562 → 10,882,483 |
| Categories.Isomorphism | 0.202 → 0.199 | −2.42% | −5.88% | 2,769,407 → 2,516,932 |
| Categories.Displayed.BinProduct | 0.177 → 0.169 | −4.83% | −7.98% | 1,705,185 → 1,342,101 |
| Foundations.HLevels | 0.120 → 0.118 | −1.20% | −1.94% | 563,527 → 546,054 |
| Data.Nat.Properties | 0.197 → 0.197 | −0.23% | 0.00% | 423,804 → 423,804 |
