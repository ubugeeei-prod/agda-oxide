# Written families at a fixed index

[Decision 1255](../../../decisions/1255_fixed_fibre.md) · [Tests](../../../../agda-oxide/semantics/elab/constraints/generalization_test.ml)

## Differential checks

Compare 6978d19f with the changed build on the following template.
Substitute each of `x y a b` for each of X and Y. Repeat with both
occurrences of the equality reversed. Repeat the 32 cases with the
declarations for `f g` and `x y u v` interchanged.

```agda
{-# OPTIONS --safe --without-K #-}
module sample where
open import Agda.Builtin.Equality using (_≡_; refl)
private
  variable
    A B C : Set
    P : A → Set
    x y u v : A
    f g : (x : A) → P x

test : (a b : A) → (p : P X) → p ≡ f Y → p ≡ f Y
test _ _ _ p = p
```

Run `agda --no-libraries --double-check sample.agda` and
`ag2o check --no-libraries --eval-mode MODE sample.agda`.
Reference, cached, native and projection agreed after the change.

| Agda | Before | After | Cases |
| --- | --- | --- | ---: |
| Accept | Accept | Accept | 32 |
| Reject | Accept | Reject | 16 |
| Reject | Reject | Reject | 8 |
| Reject | Accept | Accept | 8 |

The 16 changes use a local X and an outer Y. The eight remaining
disagreements use the same outer variable on both sides. Agda leaves
an unsolved constraint in those cases. These small probes do not
count towards package coverage.

## Common prefix

Repeat the [941-line equality control](../2026_12_14_endpoint_levels/README.md#equal-output-cost)
on Apple M2 Max with OxCaml 5.4.0+ox. Skip a warmup pair, then alternate
the starting build for six pairs. The 320 definitions and warning
were byte-identical. [Raw pairs](pairs.csv) give the following medians.

| Metric | Before | After |
| --- | ---: | ---: |
| Wall seconds | 0.070 | 0.065 |
| User seconds | 0.060 | 0.060 |
| Peak RSS bytes | 27,607,040 | 27,639,808 |
| Instructions | 647,942,394.5 | 647,398,652.5 |

Peak RSS increased by 32 KiB. The timing difference is below the
resolution of a single sample.
