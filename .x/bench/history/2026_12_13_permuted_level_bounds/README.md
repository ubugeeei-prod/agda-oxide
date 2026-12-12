# Generalized universe bounds

Compare `d5d8b76b` with decision 0923 on Darwin arm64 using OxCaml
`5.4.0+ox` and the Dune development profile. The first equality
checks a bound under a permuted context and the second fixes the
answer directly. This permits equivalent checks on both revisions.
The proof using two reciprocal bounds failed on the baseline.

Write `_build/level_bench.agda` as follows, repeating the final two
lines with suffixes 0 through 63. Agda 2.8.0 accepts the input
with `--safe --double-check`.

```agda
{-# OPTIONS --safe --without-K #-}
module level_bench where
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Primitive using (Level; _⊔_)

private variable a : Level

data Bounds (a b : Level) : Set where
  both : (a ⊔ b) ≡ a → b ≡ a → Bounds a b

infer0 : (X : Set a) → Bounds a _
infer0 X = both refl refl
```

Use `/usr/bin/time -lp` with fresh `agx check --jobs 1` processes
and 16 copies of the same path in each call. Alternate binary order
and discard one warm-up pair. Every run exited successfully and
reported 66 definitions per input.

| Median over [nine pairs](samples.csv) | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.05 | 0.05 |
| User seconds | 0.03 | 0.03 |
| Maximum RSS in bytes | 21,233,664 | 21,397,504 |
| Retired instructions | 460,324,186 | 460,166,376 |

Median peak RSS increased by 160 KiB. Neither median time changed
at the timer resolution.
