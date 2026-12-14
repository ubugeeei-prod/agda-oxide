# Inferring the two domains of a coproduct map

[Decision 1383](../../../decisions/1383_map_domains.md) · [New paths](additions.txt) · [Replay](direct.tsv) · [Root timings](modes.tsv) · [Reduced cases](cases.tsv) · [Samples](samples.tsv)

The [pinned agda-unimath revision](https://github.com/UniMath/agda-unimath/tree/6ccc9c784201eb7c07f0cdc4eb646d20c5d36817)
now has **1,887 of 3,071** checked files. Three additions cover
coproduct decompositions, Cauchy products of species and products
of their Cauchy series.

## Additional projects

The [3,073 distinct paths](current.txt) cover at least 32.61% of 9,424
files across 47 additional projects. The [previous inventory](../2026_12_14_application_refinement/current.txt)
contributes 3,070 paths. The three additions are independent of the
[Cubical version](../2026_12_14_project_dependencies/README.md#cubical-categorical-logic).
The cumulative counts are 3,020 with v0.9, 3,023 with 2d159b4d and
3,071 with f92da774. The union counts each file once.

## Reproduce the source checks

Set `U=.x/fixtures/git/agda_unimath/src`. For each path in
[additions.txt](additions.txt) run a separate
`ag2o check --jobs 1 --diagnostics compact --include "$U" "$FILE"`.
[The replay](direct.tsv) records elapsed seconds including startup
and paths relative to `U`. All three exited 0 without diagnostics
at default limits and reported 76 definitions altogether.

The comparison uses `24edc21e` as its baseline. The
baseline stopped at 264:7 in `foundation/coproduct-decompositions.lagda.md`
on an unsolved implicit argument. Adding `--eval-mode MODE` to the
first candidate command for that file returned identical output with 55
definitions in reference, cached, native and projection modes.
[Timings](modes.tsv) use `/usr/bin/time -lp` once per mode.
The final build reuses the parsed prefix when grouping applications.
It repeated all three successful file checks and the reduced cases.
The paired control below compares the baseline and final builds.

The [initial survey](probes.tsv) used a private native link of the
candidate. Ten other roots still failed in arithmetic laws, the
dependent binomial theorem or Cauchy products in subuniverses.
They contribute no coverage. Diagnostics are truncated to 260 characters.

Agda 2.8.0 accepted all 13 candidates in an isolated copy of 328
original source files and the library file. Matching dependencies
reused 291 interfaces from earlier checks. All 13 candidates were
among the 37 freshly checked modules. Save this driver in
`src/cluster.agda` without changing library sources or options.

```agda
{-# OPTIONS --guardedness #-}
module cluster where
import species.dirichlet-exponentials-species-of-types
import species.exponentials-cauchy-series-of-types
import species.products-cauchy-series-species-of-types-in-subuniverses
import species.exponentials-cauchy-series-of-types-in-subuniverses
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
The four modes gave identical output on each example. All four
positive examples newly pass. All six negatives remain rejected,
covering the unit index, source, target, function domain, a hole
and an erased argument.

## Equal-output control

Build both CLIs with OxCaml 5.4.0+ox on Apple M2 Max.
Begin `control.agda` with these lines.

```agda
{-# OPTIONS --safe --without-K #-}
module control where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤; tt)

data Sum (A B : Set) : Set where
  left : A → Sum A B
  right : B → Sum A B

map : {A B X Y : Set} → (A → X) → (B → Y) → Sum A B → Sum X Y
map f g (left x) = left (f x)
map f g (right y) = right (g y)

id : {A : Set} → A → A
id x = x

get : {B : ⊤ → Set} (x : ⊤) → Σ ⊤ B → B x
get tt p = snd p

```

Append this pair for each suffix `N` from 0 through 159. The
constant family allows both versions to check the same map.

```agda
testN : Sum Nat (Σ ⊤ (λ _ → Nat)) → Set
testN s = left zero ≡ (map id (get tt)) (id s)
```

Agda double checked the control. Warm up both binaries once and run
`/usr/bin/time -lp ag2o check --jobs 1 --diagnostics compact` with
eight copies of `control.agda`. Repeat the order before, after, after,
before four times. Each invocation printed the same eight results of
166 definitions.

| Median of eight | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.195 | 0.190 |
| User seconds | 0.11 | 0.11 |
| Peak RSS bytes | 24,600,576 | 25,452,544 |
| Retired instructions | 1,459,786,836 | 1,448,586,701 |

Peak RSS rose 851,968 bytes and median user time was unchanged.
Instructions fell about 0.77%. Other package checks ran concurrently.

| Input | SHA-256 |
| --- | --- |
| Coproduct decompositions | `bfbbe430fe269dcc9b1d8e7fe5a0cb2725650cff20ba13d156b01f190a9566fe` |
| Control | `e8f1d52b382f729ef7c9be36c0e11bd66f0044fee35bc2343a46b0fbe7d6abe6` |
| Baseline | `910a8c3bff96ce2f76a8740a242497e299e5bb4325783bc543f23aec8ff40713` |
| Final | `828fbb3bc3d9dca11f68ac8ddc1cec40e54634a86fc9ec2ac9d24fc0168b17ce` |
| First candidate | `b943568a3625240f768c2276163c9fa09be19df38e64dae157d14cb90f540e93` |
| Initial survey | `776a913cc4fac27d06642756ad1487e7929b61b2cafbc2a4d9419455540b7ea7` |
