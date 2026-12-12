# Existing path inference after collecting nested applications

Compare `2b5dca85` with [decision 0844](../../../decisions/0844_nested_path_assignment.md)
on macOS arm64 using OxCaml 5.4.0+ox. Check the following safe
Cubical module with `test` repeated under 96 distinct names.

```agda
{-# OPTIONS --safe --cubical #-}
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

module _ (x y : Nat) (q : x ≡ y) (F : (I → Nat) → Set) where
  helper : (s : x ≡ y) → F (λ i → s i) → F (λ i → s i)
  helper _ t = t
  test : F (λ i → q i) → F (λ i → q i)
  test t = helper _ t
```

Agda 2.8.0 accepts the repeated workload with double checking.
Both builds report 97 definitions per input. Each fresh process
checks ten copies of the same path with `agx check --safe --jobs 1`.
The values are medians of nine alternating pairs after a warmup pair,
measured with `/usr/bin/time -lp`.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.04 | 0.03 | 21364736 | 436448295 |
| Nested paths | 0.04 | 0.03 | 21561344 | 436128191 |

Median peak RSS increased by 192 KiB. Times were unchanged at the
timer resolution. The newly accepted square changes the result, so
the paired measurement uses the existing one-dimensional case.
