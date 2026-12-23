{-# OPTIONS --safe --without-K #-}

module restricted_clauses where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

module _ {Term Value : Set} (value : Term → Value)
  (unfold : Term → Maybe Term)
  (sound : ∀ term {body} → unfold term ≡ just body → value body ≡ value term)
  where

  -- Unfold at most [fuel] definitions.
  expand : ℕ → Term → Term
  expand zero term = term
  expand (suc fuel) term with unfold term
  ... | just body = expand fuel body
  ... | nothing = term

  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  -- Expanding aliases never changes what a term stands for, however many
  -- of them the bound allows.
  preserved : ∀ fuel term → value (expand fuel term) ≡ value term
  preserved zero term = refl
  preserved (suc fuel) term with unfold term in step
  ... | just body = trans (preserved fuel body) (sound term step)
  ... | nothing = refl
