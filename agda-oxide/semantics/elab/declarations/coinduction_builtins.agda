{-# OPTIONS --safe --without-K #-}

module coinduction_builtins where

open import Agda.Builtin.Equality using (_≡_; refl)

-- FLAT is the one field of the record whose constructor is SHARP.
record Delay (A : Set) : Set where
  no-eta-equality
  constructor sharp
  field flat : A

open Delay using (flat)

flat-sharp : ∀ {A : Set} (x : A) → flat (sharp x) ≡ x
flat-sharp x = refl
