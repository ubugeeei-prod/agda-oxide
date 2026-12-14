{-# OPTIONS --safe --without-K #-}
-- feature: without_k/pattern lambdas use the source clause context
-- expect: accept
module ch32_without_k.ex19_pair_decision where

-- The first clause splits on equality of the first components. The
-- pattern lambda in the second clause checks with those components
-- still independent, so pair equality can refine both components.

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

data Empty : Set where

data Dec (P : Set) : Set where
  yes : P → Dec P
  no : (P → Empty) → Dec P

Pair : Set
Pair = Σ Bool (λ _ → Bool)

decidePair : ∀ {x x′ y y′ : Bool} → Dec (x ≡ x′) → Dec (y ≡ y′) →
  Dec (_≡_ {A = Pair} (x , y) (x′ , y′))
decidePair (yes refl) (yes refl) = yes refl
decidePair (yes _) (no unequal) = no (λ { refl → unequal refl })
decidePair (no unequal) _ = no (λ { refl → unequal refl })

agrees : ∀ {P : Set} → Dec P → Bool
agrees (yes _) = true
agrees (no _) = false

distinct : false ≡ true → Empty
distinct ()

equalPair : agrees (decidePair (yes (refl {x = true})) (yes (refl {x = false}))) ≡ true
equalPair = refl

unequalPair : agrees (decidePair (yes (refl {x = true})) (no distinct)) ≡ false
unequalPair = refl
