# Nested projections in agda-unimath

[Decision 1376](../../../decisions/1376_nested_projection.md) · [New paths](additions.txt) · [Per-file checks](probes.tsv) · [Root timings](modes.tsv) · [Reduced cases](cases.tsv) · [Samples](samples.tsv)

The [pinned agda-unimath revision](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817)
now has **1,872 of 3,071** checked files. The previous checker stopped
at 202:23 of `higher-group-theory/transitive-higher-group-actions.lagda.md`
when splitting a proof of equality between projections. Six modules
now pass, including the orbit-stabilizer theorem for concrete groups.

## Additional projects

The [3,058 distinct paths](current.txt) cover at least 32.45% of 9,424
files across 47 additional projects. The [previous inventory](../2026_12_14_hidden_domains/current.txt)
contributes 3,052 paths. The six additions are independent of the
[Cubical version](../2026_12_14_project_dependencies/README.md#cubical-categorical-logic).
The cumulative counts are 3,005 with v0.9, 3,008 with 2d159b4d and
3,056 with f92da774. The union counts each file once.

## Reproduce the source checks

Set `U=.x/fixtures/git/agda_unimath/src`. For each path in
[additions.txt](additions.txt) run a separate
`ag2o check --jobs 1 --diagnostics compact --include "$U" "$FILE"`.
All six files returned exit 0 without diagnostics at the default limits.
They reported 127 definitions. The [per-file log](probes.tsv)
uses paths relative to `U` and records elapsed seconds including startup.
Two other candidates still stop at an unsolved implicit argument in
`synthetic-homotopy-theory/connected-set-bundles-circle.lagda.md`
at 69:29. Both are excluded from the count.

For transitive-higher-group-actions, adding `--eval-mode MODE` returned
identical output with 31 definitions in reference, cached, native and
projection modes. The [timings](modes.tsv) use `/usr/bin/time -lp` once
per mode under concurrent load.

Agda 2.8.0 accepted all six additions in an isolated copy of 344 original
source files and the library file. Matching dependencies reused 303
interfaces from the [hidden patterns](../2026_12_14_hidden_copatterns/README.md),
[binder projections](../2026_12_14_binder_projections/README.md) and
[hidden domains](../2026_12_14_hidden_domains/README.md) checks.
All six additions were among the 41 freshly checked modules.
Save this driver in `src/cluster.agda`.

```agda
module cluster where
import group-theory.normal-subgroups-concrete-groups
import group-theory.orbit-stabilizer-theorem-concrete-groups
```

Run from the copy's root.

```sh
agda --no-libraries --without-K --exact-split --no-import-sorts --auto-inline \
  --no-require-unique-meta-solutions -WnoWithoutKFlagPrimEraseEquality \
  --no-postfix-projections --double-check -i src src/cluster.agda +RTS -M3000m -RTS
```

## Reduced examples

In [cases.tsv](cases.tsv) replace each literal `\n` in the source column
with a line break and append a final newline. Compare
`agda --no-libraries --double-check -i . TARGET` with
`ag2o check --jobs 1 --diagnostics compact --eval-mode MODE TARGET`.
The four modes gave identical output on each example. All ten Agda
rejections stayed rejected. Six of its ten successes newly passed.
The remaining four have a dependency through the source slot type,
a same-slot equation or an erased source field. The current rule
deliberately leaves these cases undecided.

The same commands on `indices.agda` including `NestedField` succeeded
in Agda and all four modes. Ag2O checked 341 definitions.

## Equal-output control

Build the pair with OxCaml 5.4.0+ox on Apple M2 Max from `3739e121`
with shared native dependencies, `-O3 -opaque -zero-alloc-check all`
and the [allocation probe](../2026_12_14_distinct_heads/README.md#equal-output-measurements).
Vary only `indices.ml`. Begin `control.agda` with these lines.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
record Pair : Set where
  constructor pair
  field left right : Nat
open Pair using (left; right)
```

Append this pair for each suffix `N` from 0 through 159. Both variants
can solve the first field with a closed constructor. This exercises
the existing branch immediately after the new projection case.

```agda
testN : (p : Pair) → left p ≡ zero → p ≡ pair zero (right p)
testN p refl = refl
```

Agda double checked the control. Warm up both binaries once and run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` with
eight copies of `control.agda`. Repeat the order before, after, after,
before four times. Each invocation printed the same eight results of
164 definitions.

| Median of eight | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.12 | 0.12 |
| User seconds | 0.06 | 0.06 |
| Allocated bytes | 92,760,112 | 92,760,112 |
| Peak RSS bytes | 22,757,376 | 22,568,960 |
| Retired instructions | 1,222,995,174.5 | 1,223,015,909.5 |

Median elapsed time and allocation were unchanged. Instructions rose
by less than 0.01% and peak RSS fell by 188,416 bytes.

| Input | SHA-256 |
| --- | --- |
| Transitive higher group actions | `6914221bd32efe59341315393a25c9aab0c91f70a7b9ec744e993e430577aa62` |
| Control | `c98f01d785dd24f9382b378959d2ef71f58709fe481660766ba2c9ddbc7f75b2` |
| Paired baseline | `ed8dac25956e28c2275b0653a93ca0ee36e6cad16968acd5c2292a9e0236be6e` |
| Paired change | `a5f7691a321aa5006b8655f7947028627473f370f2b60bdf4bfb52a05691881b` |
| Differential baseline | `5b3d9a639e2766969172cb928936a2fcccf4b9c325635c8fddf1523e4f32e8cf` |
| Differential candidate | `c7d4e4f5593068444fc5306d5d959185c3efd4576811d450166515e120766c4a` |
