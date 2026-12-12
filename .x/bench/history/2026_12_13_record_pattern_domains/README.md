# Checking pattern lambdas over dependent records

Compare `ff0fa3d9` with decision 0893 on Darwin arm64, OxCaml
`5.4.0+ox`, Dune development profile. The two operands belong to
one application, so the existing operand planner can solve the record
family before checking the pattern on both revisions. Parenthesizing
the partial application instead is the compatibility test in
`expression.agda` and failed on the baseline.

Write `_build/bag_bench.agda` as follows, repeating the last four
lines with suffixes 0 through 23. Agda 2.8.0 accepts this source.

```agda
{-# OPTIONS --safe --without-K #-}
module bag_bench where
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

apply : {P : ℕ → Set} → (Σ ℕ P → ℕ) → Σ ℕ P → ℕ
apply f pair = f pair

witness : Σ ℕ (λ n → n ≡ zero)
witness = zero , refl

result0 : ℕ
result0 = apply (λ { (_ , refl) → 1 }) witness
test0 : result0 ≡ 1
test0 = refl
```

Run fresh `agx check --jobs 1` processes with 16 copies of this path
under `/usr/bin/time -lp`. Alternate binary order and discard one
warm-up pair. All runs exited successfully, reporting 74 definitions
for every input.

| Median over [nine pairs](samples.csv) | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.04 | 0.04 |
| User seconds | 0.03 | 0.02 |
| Maximum RSS in bytes | 20,430,848 | 20,332,544 |
| Retired instructions | 398,120,605 | 399,109,820 |

The additional domain check costs about 0.25% more instructions on
this workload. Pair 4 took 0.01 s longer. Median wall time stayed
equal at this timer resolution.
