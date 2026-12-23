{-# OPTIONS --safe --without-K #-}

module context_pairs where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

-- A split fixed one component of a pair. A function of the whole pair becomes
-- a function of the projections that are still free, and agrees with it on
-- every pair the split allows.
module Head {A B C : Set} (whole : A × B → C) (head : A) where

  from-tail : B → C
  from-tail tail = whole (head , tail)

  agrees : (pair : A × B) → fst pair ≡ head →
           from-tail (snd pair) ≡ whole pair
  agrees pair refl = refl

module Middle {A B C D : Set} (whole : A × (B × C) → D) (middle : B) where

  from-ends : A → C → D
  from-ends head tail = whole (head , (middle , tail))

  agrees : (pair : A × (B × C)) → fst (snd pair) ≡ middle →
           from-ends (fst pair) (snd (snd pair)) ≡ whole pair
  agrees pair refl = refl

-- Both indices of a nested pair can be fixed.
module Indices {A B C D : Set} (whole : A × (B × C) → D)
               (first : A) (second : B) where

  from-rest : C → D
  from-rest rest = whole (first , (second , rest))

  agrees : (pair : A × (B × C)) → fst pair ≡ first → fst (snd pair) ≡ second →
           from-rest (snd (snd pair)) ≡ whole pair
  agrees pair refl refl = refl
