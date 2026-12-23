{-# OPTIONS --safe --without-K #-}

module host_glue where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc)

data Kind : Set where
  erased value callback : Kind

data Passed : Set where
  as-is wrapped : Passed

-- The host function takes the arguments that are not erased. A callback
-- crosses as a function that runs the closure's effect.
passed : List Kind → List Passed
passed [] = []
passed (erased ∷ kinds) = passed kinds
passed (value ∷ kinds) = as-is ∷ passed kinds
passed (callback ∷ kinds) = wrapped ∷ passed kinds

-- The Wasm import has one parameter for each kind with a type.
parameters : List Kind → Nat
parameters [] = 0
parameters (erased ∷ kinds) = parameters kinds
parameters (value ∷ kinds) = suc (parameters kinds)
parameters (callback ∷ kinds) = suc (parameters kinds)

length : List Passed → Nat
length [] = 0
length (_ ∷ rest) = suc (length rest)

agree : ∀ kinds → length (passed kinds) ≡ parameters kinds
agree [] = refl
agree (erased ∷ kinds) = agree kinds
agree (value ∷ kinds) rewrite agree kinds = refl
agree (callback ∷ kinds) rewrite agree kinds = refl
