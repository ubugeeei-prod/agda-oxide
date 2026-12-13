# Path fields in the cumulative hierarchy

Add two original sources to the [previous 794 files](../2026_12_14_iterative_sets/checked.txt)
for [796 of 1,257](checked.txt) in Cubical f92da774 (63.33%).
Agda 2.8.0 checked both with `--no-default-libraries` and the package
flags. All four Ag2O modes agreed using `ag2o check --jobs 1 --diagnostics
compact --eval-mode MODE --include ROOT ROOT/FILE` at default limits.

| Module under Cubical | Definitions |
| --- | ---: |
| `HITs.CumulativeHierarchy.Base` | 83 |
| `Data.IterativeSets.IsCumulativeHierarchy` | 35 |

The [point clause and termination changes](../../../decisions/1228_path_fields.md)
move the first file past lines 45 and 73. A development run of
`CumulativeHierarchy.Properties` was stopped after more than a minute
and over 6 GiB of resident memory. It contributes no success.

## Matched workload

Use OxCaml 5.4.0+ox on an Apple M2 Max. Save this example as
`control.agda`. Repeat the two definitions starting with `F0` and
`fold0` for suffixes 0 through 199. Agda 2.8.0 accepted the 408
definitions with `--no-libraries --double-check --ignore-interfaces`.
The first example does not require a pair pattern. The second has an
independent decreasing natural argument. Both builds can therefore
check the same source through the affected paths.

```agda
{-# OPTIONS --safe --cubical #-}
module control where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I)

data D : Set₁ where
  point : Set → D
  other : D
  loop : (X : Set) → point X ≡ point X

select : {A : Set} → (A → Nat) → Set
select {A} _ = A

data Tree : Set where
  leaf : Tree
  node : (f g : Nat → Tree) → f zero ≡ g zero → Tree

F0 : D → Set
F0 (point X) = Σ X (λ _ → Nat)
F0 other = Nat
F0 (loop X i) = select {A = F0 (point X)} (λ _ → zero)

fold0 : Nat → Tree → I → Nat
fold0 zero _ _ = zero
fold0 (suc n) leaf i = zero
fold0 (suc n) (node f g p) i = fold0 n (p i) i
```

Compare b417950c and the changed checker with
`/usr/bin/time -lp ag2o check --jobs 1 --no-libraries --diagnostics compact`
and twelve copies of the path per invocation. Warm each build once.
Alternate the starting build over [six pairs](pairs.csv), starting
with the baseline. All twelve runs had identical stdout and empty
stderr. Medians follow.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.22 | 0.21 | 29,007,872 | 2,179,234,349 |
| After | 0.22 | 0.21 | 29,540,352 | 2,190,552,660.5 |

Wall and user time were unchanged at this resolution. Peak RSS
increased by 520 KiB and instructions by 0.52%.
