# Inferred arguments from dependent projections

Compare `07bd2078` with decision 0883 on Darwin arm64 using OxCaml
`5.4.0+ox` and the Dune development profile. The workload infers
arguments from second projections without an index split, so both
binaries can check every declaration. Agda 2.8.0 accepts the source.

Write `_build/pair_bench.agda` as follows, repeating the last two lines
with suffixes 0 through 31.

```agda
{-# OPTIONS --without-K --safe #-}
module pair_bench where
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

module _ {I : Set} {A : I → Set}
         (R : {i j : I} → A i → A j → Set)
         (g : {i : I} {x y : A i} → R {i} {i} x y → R {i} {i} x y) where
  f0 : {x : Σ I A} → R (snd x) (snd x) → R (snd x) (snd x)
  f0 p = g p
```

Use `/usr/bin/time -lp` on fresh `agx check --jobs 1` processes, each
with 16 copies of the same path. Alternate binary order, omitting one
warm-up pair. Each process exited successfully and reported 32
definitions for every input.

| Median over [nine pairs](samples.csv) | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.06 | 0.06 |
| User seconds | 0.05 | 0.04 |
| Maximum RSS in bytes | 21,020,672 | 20,905,984 |
| Retired instructions | 613,839,917 | 610,127,248 |

Pairs 3 and 7 used more peak memory after the change. Median elapsed
time was equal at this timer resolution.
