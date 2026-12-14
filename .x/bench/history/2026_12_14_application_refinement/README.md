# Dependent witnesses in agda-unimath

[Decision 1378](../../../decisions/1378_application_refinement.md) · [New paths](additions.txt) · [Per-file checks](probes.tsv) · [Root timings](modes.tsv) · [Reduced cases](cases.tsv) · [Samples](samples.tsv)

The [pinned agda-unimath revision](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817)
now has **1,884 of 3,071** checked files. The previous checker stopped
at 170:17 of `foundation/set-presented-types.lagda.md` on an unsolved
implicit argument. The corrected argument list lets twelve modules
pass, including finite groups and the main classes of Latin squares.

## Additional projects

The [3,070 distinct paths](current.txt) cover at least 32.58% of 9,424
files across 47 additional projects. The [previous inventory](../2026_12_14_nested_projection/current.txt)
contributes 3,058 paths. The twelve additions are independent of the
[Cubical version](../2026_12_14_project_dependencies/README.md#cubical-categorical-logic).
The cumulative counts are 3,017 with v0.9, 3,020 with 2d159b4d and
3,068 with f92da774. The union counts each file once.

## Reproduce the source checks

Set `U=.x/fixtures/git/agda_unimath/src`. For each path in
[additions.txt](additions.txt) run a separate
`ag2o check --jobs 1 --diagnostics compact --include "$U" "$FILE"`.
All twelve files returned exit 0 without diagnostics at the default limits.
They reported 496 definitions. The [per-file log](probes.tsv)
uses paths relative to `U` and records elapsed seconds including startup.

The differential builds used the checker from `aceb7de3` with the
record-fold prototype in both binaries. Only `context.ml` differed. Adding `--eval-mode MODE` for set-presented-types returned
identical output with 25 definitions in reference, cached, native and
projection modes. The [timings](modes.tsv) use `/usr/bin/time -lp` once
per mode under concurrent load.

Agda 2.8.0 accepted all twelve additions in an isolated copy of 559
original source files and the library file. Matching dependencies reused
509 interfaces from the [hidden patterns](../2026_12_14_hidden_copatterns/README.md),
[binder projections](../2026_12_14_binder_projections/README.md),
[hidden domains](../2026_12_14_hidden_domains/README.md) and
[nested projection](../2026_12_14_nested_projection/README.md) checks.
All twelve additions were among the 50 freshly checked modules.
Save this driver in `src/cluster.agda`. The driver needs guardedness
to import pi-finite-types. All library files retain their original options.

```agda
{-# OPTIONS --guardedness #-}
module cluster where
import univalent-combinatorics.main-classes-of-latin-squares
import univalent-combinatorics.pi-finite-types
import finite-group-theory.finite-commutative-monoids
import finite-group-theory.finite-groups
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
The four modes gave identical output on each example. All six Agda
successes newly passed. All seven rejections stayed rejected, covering
both fields, an unsolved hole, nontermination, erasure, irrelevance
and a repeated reflexive split under `--without-K`.

The same commands on `context.agda` including `ApplicationRefinement`
succeeded in Agda and all four modes. Ag2O checked 178 definitions.

## Equal-output control

Build the pair with OxCaml 5.4.0+ox on Apple M2 Max from `7f4442a3`
with shared native dependencies, `-O3 -opaque -zero-alloc-check all`
and the [allocation probe](../2026_12_14_distinct_heads/README.md#equal-output-measurements).
Vary only `context.ml`. Begin `control.agda` with these lines.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; fst; snd)
same : {A : Set} (x : A) → x ≡ x
same x = refl
```

Append this pair for each suffix `N` from 0 through 159. Both variants
can project the free witness when a constructor with an argument
fixes the first field. This exercises the same branch on equal output.

```agda
testN : {B : Nat → Set} (p : Σ Nat B) (x : Nat) → fst p ≡ suc x → snd p ≡ snd p
testN p x refl = same (snd p)
```

Agda double checked the control. Warm up both binaries once and run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` with
eight copies of `control.agda`. Repeat the order before, after, after,
before four times. Each invocation printed the same eight results of
161 definitions.

| Median of eight | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.185 | 0.18 |
| User seconds | 0.12 | 0.12 |
| Allocated bytes | 204,406,216 | 204,406,216 |
| Peak RSS bytes | 27,164,672 | 27,197,440 |
| Retired instructions | 1,776,578,031.5 | 1,776,731,615.5 |

Allocation and user time were unchanged. Peak RSS rose 32,768 bytes
and instructions rose by less than 0.01%. The wall time difference
is below one timer tick.

| Input | SHA-256 |
| --- | --- |
| Set-presented types | `788e66aa8d3247baaf8d33696fa000c6373e0f73ae3ab9a0d06d42e9a3284b1a` |
| Control | `6ef2d3346f715913f0f71ba998e84356067cf3927f888b3354e5c9bd3900e953` |
| Paired baseline | `19c3f07c33d6e87b59036f4f8c79663f3db018e22f0f987178bac11a096fafc9` |
| Paired change | `a9f8d2d97ecc4aea5898f53181a53f294df058bd6307a5dbcf480763a11029e0` |
| Differential baseline | `a03a7f46e68eaf1c7c4ad4303edbe361fef4ac0ff190b07b398b1a90f5d85ce5` |
| Differential candidate | `285acc8487154933f1b85d5c940914e45eecf72ba9f923df50767570dcd4d8d4` |
