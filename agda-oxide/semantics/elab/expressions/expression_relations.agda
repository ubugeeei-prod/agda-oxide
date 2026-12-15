{-# OPTIONS --safe --without-K #-}

module expression_relations where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- The relation comes from the operation passed as an argument. Comparing
-- its hidden binders directly leaves distinct rigid arguments for the
-- unknown relation. Both checkers elaborate the omitted relation below.
module _ (A : Set) (_∼_ : A → A → Set)
  (trans : {x y z : A} → x ∼ y → y ∼ z → x ∼ z) where

  join : (R : A → A → Set) →
         ({x y z : A} → R x y → R y z → R x z) →
         {x y : A} → Σ A (λ k → Σ (R x k) (λ _ → R k y)) → R x y
  join _ step (_ , left , right) = step left right

  inferred : {x y : A} → Σ A (λ k → Σ (x ∼ k) (λ _ → k ∼ y)) → x ∼ y
  inferred = join _ trans

  same : {x y : A} (p : Σ A (λ k → Σ (x ∼ k) (λ _ → k ∼ y))) →
         inferred p ≡ join _∼_ trans p
  same p = refl
