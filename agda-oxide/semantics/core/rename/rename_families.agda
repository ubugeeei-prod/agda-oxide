{-# OPTIONS --safe --without-K #-}

module rename_families where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- A composition mentions its two maps but not the type between them. When
-- that hidden type is pruned the maps still determine the function.
module Composition {A B C : Set} where
  _∘_ : (B → C) → (A → B) → A → C
  (f ∘ g) x = f (g x)

  determined : (f f′ : B → C) (g g′ : A → B) →
               f ≡ f′ → g ≡ g′ → (f ∘ g) ≡ (f′ ∘ g′)
  determined f .f g .g refl refl = refl

-- The projection of an operation on pairs has a type given by the type of
-- the operation alone, so an opaque body need not be opened to check it.
module Projection (A : Set) (B : A → Set) (I : Set)
                  (operation : I → Σ A B) where
  first : I → A
  first i = fst (operation i)

  second : (i : I) → B (first i)
  second i = snd (operation i)

  whole : (i : I) → (first i , second i) ≡ operation i
  whole i = refl

-- A family of pairs is recovered in the scope [Δ] when its domain and its
-- image both are, for any map from the receiving scope.
module Pruned {Γ Δ : Set} (inverse : Γ → Δ)
              (Domain : Δ → Set) (Image : (δ : Δ) → Domain δ → Set) where
  family : Δ → Set
  family δ = Σ (Domain δ) (Image δ)

  recovered : (γ : Γ) →
    Σ (Domain (inverse γ)) (Image (inverse γ)) ≡ family (inverse γ)
  recovered γ = refl
