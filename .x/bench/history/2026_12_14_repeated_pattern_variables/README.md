# Checking repeated pattern variables

Compare the native checker at `492f615b` and the same build with the
refined pattern comparison in `clauses.ml`. Both use OxCaml 5.4.0+ox on
macOS arm64. The workload targets the common path where two constructor
arguments refine to the same variable. Both builds accept it.

Use this `Many.agda` with the last two lines repeated for each distinct
name from `value0` through `value449`. Agda 2.8.0 accepts the file with
`--safe --double-check`.

```agda
{-# OPTIONS --safe --without-K #-}
module Many where
open import Agda.Builtin.Nat using (Nat)
data At : Nat → Set where
  at : (k : Nat) → At k
value0 : ∀ {k} → At k → At k → Nat
value0 (at k) (at k) = k
```

Each invocation of `ag2o check --safe --jobs 1` takes the same file
twelve times. Compare stdout byte for byte, including all twelve reports
of 452 definitions. Measure the entire process with `/usr/bin/time -lp`.
Alternate order within pairs, discard warmup pair 0 and take the median
of each column over pairs 1–9 in [the samples](samples.csv).

| Build | Wall (s) | User (s) | System (s) | Peak RSS (bytes) |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.14 | 0.12 | 0.01 | 26,607,616 |
| After | 0.14 | 0.12 | 0.01 | 28,360,704 |

The elapsed medians agree at timer resolution. Median peak RSS increased
by 6.6% with overlapping sample ranges. This comparison excludes the new
conversion cases because the baseline exits on the first such clause.
