# Checking a catch-all that applies a pattern lambda

Compare the native checker at `25e25ba6` with the clause helper change
on macOS arm64 and OxCaml 5.4.0+ox. Use `Branches.agda` with the four
definitions repeated for suffixes 0 through 119. The catch-all is reached
through one constructor branch. The laws check results from both clauses.
Agda 2.8.0 accepts the file with `--safe --double-check`.

```agda
{-# OPTIONS --safe --without-K #-}
module Branches where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
case_of_ : {A B : Set} → A → (A → B) → B
case x of f = f x
value0 : Nat → Nat
value0 zero = 2
value0 n = case n of λ where
  zero → 3
  (suc k) → k
first0 : value0 0 ≡ 2
first0 = refl
second0 : value0 1 ≡ 0
second0 = refl
tail0 : value0 5 ≡ 4
tail0 = refl
```

Pass the same file twelve times to `ag2o check --safe --jobs 1` and
measure the whole process with `/usr/bin/time -lp`. All results were
byte-identical with twelve reports of 601 definitions. Alternate the run
order within pairs. Discard warmup pair 0 and take medians over pairs
1–9 in [the samples](samples.csv).

| Build | Wall (s) | User (s) | System (s) | Peak RSS (bytes) |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.13 | 0.11 | 0.01 | 25,542,656 |
| After | 0.13 | 0.11 | 0.01 | 25,411,584 |

The time medians agree at timer resolution. Peak RSS ranges overlap.
In a separate run, matching `suc zero` in the first clause instead of
`zero` left two branches for the catch-all. With the laws adjusted to
the new results, both checkers accepted the file. Sharing the lambda
across those branches reduced the reported definition count from 721
to 601. The timing comparison excludes that run.
