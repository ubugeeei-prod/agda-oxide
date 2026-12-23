{-# OPTIONS --safe --without-K #-}

module generalized_projections where

open import Agda.Builtin.Nat using (zero; suc; _+_; _<_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Recover the structures of a map from an argument in a generalized
-- signature. Each projected field belongs to the same bound parameter.
module GeneralizedImage where
  open import Agda.Builtin.Sigma using (Σ; fst; snd)
  record Point (A : Set) : Set where
    field base : A

  Bundle : Set₁
  Bundle = Σ Set Point
  variable
    G H : Bundle

  record Preserves {A B : Set} (s : Point A) (f : A → B) (t : Point B) : Set where
    field law : f (Point.base s) ≡ Point.base t

  Map : Bundle → Bundle → Set
  Map X Y = Σ (fst X → fst Y) (λ f → Preserves (snd X) f (snd Y))

  Image : Map G H → fst H → Set
  Image {G = G} f y = Σ (fst G) (λ x → fst f x ≡ y)

  idImage : (f : Map G H) (y : fst H) → Image f y → Image f y
  idImage f y i = i
