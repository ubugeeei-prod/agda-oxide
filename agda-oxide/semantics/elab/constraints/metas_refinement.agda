{-# OPTIONS --safe --without-K #-}

module metas_refinement where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- An unknown type over a context is refined to a function type whose parts
-- are unknown over the same context, the codomain also over its input.
-- Every type family with a function type arises from such parts, so the
-- refinement does not choose anything.
module Refinement (Γ : Set) where

  Parts : Set₁
  Parts = Σ (Γ → Set) (λ A → (γ : Γ) → A γ → Set)

  function-type : Parts → Γ → Set
  function-type (A , B) γ = (x : A γ) → B γ x

  record Function (T : Γ → Set) : Set₁ where
    constructor function
    field
      parts : Parts
      agrees : ∀ γ → T γ ≡ function-type parts γ

  refines : (parts : Parts) → Function (function-type parts)
  refines parts = function parts (λ _ → refl)

-- A pattern spine names each variable once. The same variables then serve
-- as the spine of the new unknowns.
module Spines (Variable : Set) (same : Variable → Variable → Bool) where

  member : Variable → List Variable → Bool
  member x [] = false
  member x (y ∷ ys) with same x y
  ... | true = true
  ... | false = member x ys

  distinct : List Variable → List Variable → Bool
  distinct seen [] = true
  distinct seen (x ∷ xs) with member x seen
  ... | true = false
  ... | false = distinct (x ∷ seen) xs

  -- A repeated variable is refused wherever the second use stands.
  refuses-seen : ∀ x seen xs → member x seen ≡ true → distinct seen (x ∷ xs) ≡ false
  refuses-seen x seen xs known rewrite known = refl
