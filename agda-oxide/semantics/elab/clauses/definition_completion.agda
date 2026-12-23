{-# OPTIONS --safe --without-K #-}

module definition_completion where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A compiled point clause must justify every nested use of the same
-- recursor. The point rule for one layer suffices for any finite depth.
module NestedPoint {T A : Set} (node : T → T) (step : A → A)
                   (fold : T → A) (point : ∀ x → fold (node x) ≡ step (fold x)) where
  iter : ∀ {B : Set} → (B → B) → ℕ → B → B
  iter f zero x = x
  iter f (suc n) x = f (iter f n x)

  compose : ∀ {u v w} → u ≡ step v → v ≡ w → u ≡ step w
  compose refl refl = refl

  nested : ∀ n x → fold (iter node n x) ≡ iter step n (fold x)
  nested zero x = refl
  nested (suc n) x = compose (point (iter node n x)) (nested n x)
