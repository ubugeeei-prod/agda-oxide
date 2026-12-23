{-# OPTIONS --safe --without-K #-}

module index_symbolic where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Equality of a value whose type is indexed by itself, such as
-- [top refl ≡ top refl], relates two occurrences through a variable.
module _ {A : Set} where
  data At : A → A → Set where
    same : ∀ {x} → At x x

  data Top : List A → A → Set where
    top : ∀ {x y xs} → At x y → Top (x ∷ xs) y

  -- Over symbolic indices the witness relates the list head to the element.
  -- The value carries nothing beyond that relation.
  relation : ∀ {x y xs} → Top (x ∷ xs) y → x ≡ y
  relation (top same) = refl

  build : ∀ {x y xs} → x ≡ y → Top (x ∷ xs) y
  build refl = top same

  build-relation : ∀ {x y xs} (t : Top (x ∷ xs) y) → build (relation t) ≡ t
  build-relation (top same) = refl

  relation-build : ∀ {x y xs} (e : x ≡ y) → relation (build {xs = xs} e) ≡ e
  relation-build refl = refl

-- A substitution solves an equation when both sides agree under it. The
-- remaining variables give back both sides, so no information is lost.
module Substitution {A B : Set} (build : A → B) where
  record Shared (left right : B) : Set where
    constructor shared
    field
      a b : A
      left-is : build a ≡ left
      right-is : build b ≡ right

  open Shared using (a; b; left-is; right-is)

  sufficient : ∀ {left right} (s : Shared left right) → a s ≡ b s → left ≡ right
  sufficient (shared _ _ refl refl) refl = refl
