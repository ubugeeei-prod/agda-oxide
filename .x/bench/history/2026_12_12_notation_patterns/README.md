# Named syntax binder control

Compare development builds on Darwin arm64 at `d5d504d1` and with
[pattern binders](../../../decisions/0858_notation_patterns.md).
Use the following module and repeat the last two lines with the
numeric suffix ranging from 1 through 48.

```agda
{-# OPTIONS --safe #-}
module Control where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
infix 2 Σ-syntax
Σ-syntax : (A : Set) → (A → Set) → Set
Σ-syntax = Σ
syntax Σ-syntax A (λ x → B) = Σ[ x ∈ A ] B

both1 : Σ[ p ∈ (Σ Nat (λ _ → Nat)) ] fst p ≡ snd p
both1 = (2 , 2) , refl
```

Agda 2.8.0 with double checking accepted the module. Each fresh
`agx check --jobs 1` process checked twelve copies of its path.
Every pair produced identical output with 49 definitions per input.
Discard one warm-up pair and alternate order for nine measured pairs
using `/usr/bin/time -lp`. The [samples](samples.csv) give these medians.

| Build | Wall s | User s | Peak RSS bytes | Retired instructions |
| --- | ---: | ---: | ---: | ---: |
| Before | 0.04 | 0.03 | 20,742,144 | 423,653,408 |
| After | 0.04 | 0.03 | 20,742,144 | 423,672,357 |

Retired instructions increased by less than 0.01%. The control measures
the path for ordinary names. Only the changed build accepts the pair
pattern from the regression test.
