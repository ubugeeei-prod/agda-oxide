# Projected occurrences in triple equality

Compare `61fc305f` with [decision 0810](../../../decisions/0810_projected_occurrences.md)
on Darwin arm64 using OxCaml 5.4.0+ox in the Dune development profile.
The explicit `b` argument lets the baseline infer the triple endpoints.
Removing it reproduces the failure and is excluded from timings.

Use `tu_bench.agda` below and repeat the final declaration with suffixes
0 through 23. Agda 2.8.0 accepted it with double checking. Each fresh
`agx check --jobs 1` process received the same path 16 times. Both
builds checked 86 definitions per copy. Alternate order, discard one
warm-up pair and collect nine pairs with `/usr/bin/time -lp`.

Median wall time rose from 0.19 to 0.20 s and user time rose from
0.17 to 0.18 s. Median peak RSS fell from 24,657,920 to 24,412,160 bytes.
Median retired instructions increased from 1,745,557,594 to 1,746,258,342
(+0.04%). Other tasks ran concurrently. [Raw pairs](samples.csv)

```agda
{-# OPTIONS --erasure --no-projection-like #-}
module tu_bench where
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
infix -1 _,_ _,_,_
record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
record Triple (A B C : Set) : Set where
  no-eta-equality
  pattern
  constructor _,_,_
  field
    fst3 : A
    snd3 : B
    thd3 : C
open Triple
cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl
cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl
data Empty : Set where
Reflects : Set → Bool → Set
Reflects P true = P
Reflects P false = P → Empty
mapReflects : ∀ {cond} {a b : Set} → (a → b) → (b → a) → Reflects a cond → Reflects b cond
mapReflects {true} f g x = f x
mapReflects {false} f g x = λ y → x (g y)
ex0 : {A B C : Set} (x y : A) (b d : B) (c e : C) (flag : Bool)
   → x ≡ y → Reflects ((b , c) ≡ (d , e)) flag → Reflects ((x , b , c) ≡ (y , d , e)) flag
ex0 x y b d c e flag eq proof = mapReflects {b = (x , b , c) ≡ (y , d , e)}
  (λ h → cong₂ (λ a (b , c) → a , b , c) eq h)
  (cong λ h → snd3 h , thd3 h)
  proof
```
