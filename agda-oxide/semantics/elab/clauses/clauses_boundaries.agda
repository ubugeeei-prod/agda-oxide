{-# OPTIONS --safe --without-K #-}

module clauses_boundaries where

open import Agda.Builtin.Nat using (zero) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import clauses_refinement using (_⟨_⟩)

-- A unary point branch binds slot zero, then calls the owner on the
-- newest slot. A nested constructor has its own field and environment.
module UnaryPoint (V R : Set) (owner : V → R) where
  call : List V → Maybe R
  call ρ with ρ ⟨ zero ⟩
  ... | nothing = nothing
  ... | just x = just (owner x)

  bind : List V → Maybe R
  bind ρ with ρ ⟨ zero ⟩
  ... | nothing = nothing
  ... | just x = call (x ∷ ρ)

  bound-field : ∀ x ρ → bind (x ∷ ρ) ≡ just (owner x)
  bound-field x ρ = refl

  -- Suppose the outer point has already reduced to owner (step x).
  -- The checked inner branch supplies the same result as owner x.
  nested : (step : V → V) →
    (∀ x → just (owner (step x)) ≡ bind (x ∷ step x ∷ [])) →
    ∀ x ρ → bind (step x ∷ ρ) ≡ just (owner x)
  nested step checked x ρ = checked x

  -- Each label records one checked branch. Different constructors
  -- may appear at consecutive positions.
  module Chain (Label : Set) (wrap : Label → V → V)
               (checked : ∀ i x → just (owner (wrap i x)) ≡ bind (x ∷ [])) where
    build : List Label → V → V
    build [] x = x
    build (i ∷ is) x = wrap i (build is x)

    join : ∀ {x y z : Maybe R} → x ≡ y → y ≡ z → x ≡ z
    join refl p = p

    peel : ∀ is x → just (owner (build is x)) ≡ just (owner x)
    peel [] x = refl
    peel (i ∷ is) x = join (checked i (build is x)) (peel is x)
