{-# OPTIONS --safe --without-K #-}

module unify_projected_calls where

open import Agda.Builtin.Equality using (_≡_; refl)

record Pair (A : Set) : Set where
  constructor pair
  field first second : A

open Pair using (first)

transport : {A : Set} (B : A → Set) {x y : A} → x ≡ y → B x → B y
transport B refl z = z

-- The proposed reflexivity solution must reproduce the observed field.
forward : {A : Set} (B : A → Set) (x : A) (s t : B x) →
          first (transport (λ y → Pair (B y)) {x} refl (pair s t)) ≡ s
forward B x s t = refl
