{-# OPTIONS --safe --without-K #-}

module unify_singletons where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)

-- Pointwise comparison at the unique inhabitant suffices even
-- when the result type depends on the argument.
module Singleton {a b} {A : Set a} (point : A) (unique : ∀ x → point ≡ x)
                 {B : A → Set b} (f g : (x : A) → B x) where
  at : f point ≡ g point → ∀ x → f x ≡ g x
  at equal x with unique x
  ... | refl = equal

record Lift (A : Set) : Set where
  constructor lift
  field lower : A

-- Eta for Lift and unit identifies the two sides without a split.
lifted-unit : ∀ x → lift tt ≡ x
lifted-unit x = refl

constant : ∀ {A : Set} (f : Lift ⊤ → A) (x : Lift ⊤) → f (lift tt) ≡ f x
constant f = Singleton.at (lift tt) lifted-unit (λ _ → f (lift tt)) f refl
