# Pointed maps of H-spaces in agda-unimath

[Decision 1401](../../../decisions/1401_nested_point.md) · [New files](additions.txt) · [Baseline](previous.tsv) · [Replay](probes.tsv) · [Modes](modes.tsv) · [Controls](cases.tsv) · [Samples](samples.tsv)

## Additional projects

The [pinned agda-unimath revision](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817)
now has **1,908 of 3,071** files checked. Eight additions to the
[previous 3,086 files](../2026_12_15_dirichlet_products/current.txt)
give [3,094 distinct files](current.txt) out of 9,424 across
47 additional projects (32.83%). These additions are independent
of Cubical. The counts by version are 3,041 with v0.9, 3,044 with
2d159b4d and 3,092 with f92da774.

## Reproduce the source checks

The comparison uses `32a613bd` before and after changing only
`indices.ml`. Set `U=.x/fixtures/git/agda_unimath/src`. For each path
in [additions.txt](additions.txt) run a separate
`ag2o check --jobs 1 --diagnostics compact --include "$U" "$FILE"`.
The per-file logs use paths relative to `U` and record elapsed seconds
including startup.

The baseline stopped on `refl` at 223:71 of
`structured-types/morphisms-h-spaces.lagda.md`. The candidate
checked all eight files at default limits with exit 0, no diagnostics
and 78 definitions in total. The public umbrella `structured-types.lagda.md`
imports 88 modules directly and contributes zero local definitions.
Its dependency closure contains 591 source files including the root.
All of them are present in the cumulative inventory.

Adding `--eval-mode MODE` to the candidate command for morphisms-h-spaces
returned identical output with 18 definitions in reference, cached,
native and projection modes. The [mode timings](modes.tsv) use
`/usr/bin/time -lp` once per mode under concurrent load.

Agda 2.8.0 accepted all eight modules in a private copy of 599
original source files and the library file. Matching dependencies
reused 494 interfaces from earlier checks. All eight additions
were among the 105 freshly checked modules. Save this driver in
`src/cluster.agda` without changing library sources or options.

```agda
{-# OPTIONS --guardedness #-}
module cluster where
import group-theory.wild-representations-monoids
import lists.universal-property-lists-wild-monoids
import structured-types
import higher-group-theory.deloopable-groups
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
The four modes gave identical output on each example. All 15
Agda rejections remain rejected. They cover repeated splits under
`--without-K`, disabled eta at either layer, direct and indirect
dependencies, erroneous conclusions, nontermination, holes and
modalities. Six of seven Agda successes newly passed. An erased
point in `ErasedArg.agda` remains outside the rule.

The same commands on `indices.agda` including `NestedPoint` succeeded
in Agda and all four modes. Ag2O checked 351 definitions.

## Equal-output control

Build the pair with OxCaml 5.4.0+ox on Apple M2 Max from `32a613bd`
with [pointwise law inference](../../../decisions/1400_pointwise_law.md)
in both builds, shared native dependencies, `-O3 -opaque -zero-alloc-check all`
and the [allocation probe](../2026_12_14_distinct_heads/README.md#equal-output-measurements).
Vary only `indices.ml`. Begin `control.agda` with these lines.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
record Pointed : Set₁ where
  constructor pt
  field Carrier : Set
        point : Carrier
open Pointed using (Carrier; point)
```

Append this pair for each suffix `N` from 0 through 159. Both versions
handle a single projection, which reaches the existing field solver
after testing the new nested case.

```agda
testN : (p : Pointed) (f : Nat → Carrier p) (x : Nat) → point p ≡ f x → p ≡ pt (Carrier p) (f x)
testN p f x refl = refl
```

Agda double checked the control. Warm up both binaries once and run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` with
eight copies of `control.agda`. Repeat the order before, after, after,
before four times. Each invocation printed the same eight results of
164 definitions.

| Median of eight | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.15 | 0.15 |
| User seconds | 0.08 | 0.08 |
| Allocated bytes | 128,255,816 | 128,255,816 |
| Peak RSS bytes | 24,485,888 | 24,289,280 |
| Retired instructions | 1,358,234,233 | 1,358,883,214.5 |

Elapsed time, user time and allocated bytes were unchanged. Peak RSS
fell by 196,608 bytes and instructions rose by about 0.05%.

| Input | SHA-256 |
| --- | --- |
| Morphisms of H-spaces | `eab3bb7630051ae27a429e91c9b61f6d6263768fd254d7edda4358addcee4caa` |
| Control | `abaeae2b1fda94c1a08dfe4391860fcef23522990fa1379ef16be191b1bfe715` |
| Paired baseline | `d042489192afa3aa0cddc551fcb0f2441ced334f196a202680b693f86f6f34a0` |
| Paired change | `7499441215677c48fefd09ee54539b96f65a2d9c7ef3953960a2ac045daa61ea` |
| Differential baseline | `6d194978d14ea7c5f8005c54c4e4219e998cfe855da667bff3a37f3633279d8d` |
| Differential candidate | `5b0dd44b655623996416e237ab475f09e59eb874419924cd5a624ca4409db7f3` |
