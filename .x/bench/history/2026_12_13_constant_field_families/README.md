# Checking projections from transported pairs

Compare `07bd2078` with [decision 0885](../../../decisions/0885_constant_field_families.md)
on macOS arm64 with OxCaml 5.4.0+ox. Under the safe Cubical imports
of the constant-family test in `elab_test.ml`, repeat this pair of
definitions with 60 distinct names for each.

```agda
first : (A : I → Set) (B : (i : I) → A i → Set)
        (p : Σ (A i0) (B i0)) →
        fst (tr (λ i → Σ (A i) (B i)) i0 p) ≡ tr A i0 (fst p)
first A B p = refl
second : (A B : I → Set) (p : Σ (A i0) (λ _ → B i0)) → B i1
second A B p = snd (tr (λ i → Σ (A i) (λ _ → B i)) i0 p)
```

Agda 2.8.0 accepts the repeated input with double checking.
Each fresh process runs `agx check --safe --jobs 1` on ten copies
of its path. Both builds report 121 definitions per input. Medians
use nine alternating pairs after a warmup pair with `/usr/bin/time -lp`.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.10 | 0.09 | 24395776 | 959903894 |
| Constant families | 0.10 | 0.09 | 24395776 | 959878655 |

Times and peak RSS are unchanged at the measured resolution. This
comparison measures checking the projections. The new equality of
second projections changes the outcome and is tested separately.
