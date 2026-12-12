# Splitting a shared index before an independent clash

Compare `d895efd9` with decision 0903 on Darwin arm64 using
OxCaml `5.4.0+ox` and the Dune development profile. The first
equation compares the projections in question. A later Boolean
clash excludes the constructor on both revisions. This lets both
executables finish the same workload, including the additional
field comparison and dependency walk on the new version.

Write `_build/point_bench.agda` as follows, repeating the last two
lines with suffixes 0 through 31. Agda 2.8.0 also accepts the source.

```agda
{-# OPTIONS --safe --without-K #-}
module point_bench where
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

module Compare {I : Set} (A B : I → Set)
               ((x , u) : Σ I A) ((y , v) : Σ I B) where
  data Witness : I → Bool → Set where
    hit : Witness x true
  impossible0 : Witness y false → ℕ
  impossible0 ()
```

Run fresh `agx check --jobs 1` processes with 16 copies of this path
under `/usr/bin/time -lp`. Alternate binary order and discard one
warm-up pair. All runs exited successfully and reported 38
definitions for every input.

| Median over [nine pairs](samples.csv) | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.04 | 0.04 |
| User seconds | 0.02 | 0.02 |
| Maximum RSS in bytes | 19,939,328 | 19,824,640 |
| Retired instructions | 360,685,651 | 370,043,058 |

Refining the first projection costs 2.6% more retired instructions
in this repeated split workload. The timer resolved no difference
in elapsed time.
