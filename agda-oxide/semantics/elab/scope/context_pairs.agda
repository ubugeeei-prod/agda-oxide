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

-- In an inversion result the remaining evidence can depend on both
-- indices. Move it along the equality fixing the second index.
module DependentMiddle {A D : Set} {B : A → Set} {C : (a : A) → B a → Set}
                       (whole : Σ A (λ a → Σ (B a) (C a)) → D)
                       (middle : (a : A) → B a) where

  from-ends : (a : A) → C a (middle a) → D
  from-ends a tail = whole (a , (middle a , tail))

  move : (a : A) (b : B a) → b ≡ middle a → C a b → C a (middle a)
  move a .(middle a) refl tail = tail

  agrees : (a : A) (b : B a) (tail : C a b) (eq : b ≡ middle a) →
           from-ends a (move a b eq tail) ≡ whole (a , (b , tail))
  agrees a .(middle a) tail refl = refl

-- Both indices of a nested pair can be fixed.
module Indices {A B C D : Set} (whole : A × (B × C) → D)
               (first : A) (second : B) where

  from-rest : C → D
  from-rest rest = whole (first , (second , rest))

  agrees : (pair : A × (B × C)) → fst pair ≡ first → fst (snd pair) ≡ second →
           from-rest (snd (snd pair)) ≡ whole pair
  agrees pair refl refl = refl

-- A match can fix a middle field and what a later field depends on. The
-- fields that stay free determine the record, whatever else it holds.
module FixedFields {A K V D : Set} {C : K → Set}
                   (whole : A × Σ K (λ k → C k × V) → D)
                   (k : K) (c : C k) where

  from-free : A → V → D
  from-free a v = whole (a , (k , (c , v)))

  agrees : (a : A) (v : V) (rest : Σ K C) → rest ≡ (k , c) →
           from-free a v ≡ whole (a , (fst rest , (snd rest , v)))
  agrees a v .(k , c) refl = refl
