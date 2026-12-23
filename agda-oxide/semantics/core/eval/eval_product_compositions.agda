{-# OPTIONS --safe --without-K #-}

module eval_product_compositions where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)

----------------------------------------------------------------------
-- Composition on a pair, one field at a time.
--
-- Both faces of `k ∨ ~ k` cover the endpoints of k. The model reads the
-- composition at an endpoint, where it is the wall of the face that holds
-- there. Proves that pairing the compositions of the fields has the same
-- two endpoints as the pairs the walls were unpacked from.

record Pair (A B : Set) : Set where
  constructor _,_
  field
    first : A
    second : B

open Pair using (first; second)

-- The value at an endpoint: the left wall where its face holds.
compose : {A : Set} (high : Bool) → A → A → Bool → A
compose true left right true = left
compose true left right false = right
compose false left right true = right
compose false left right false = left

fieldwise : {A B : Set} (high : Bool) → Pair A B → Pair A B → Bool → Pair A B
fieldwise high left right at =
  compose high (first left) (first right) at ,
  compose high (second left) (second right) at

endpoints : ∀ {A B : Set} high (left right : Pair A B) at →
  fieldwise high left right at ≡ compose high left right at
endpoints true left right true = refl
endpoints true left right false = refl
endpoints false left right true = refl
endpoints false left right false = refl

-- The wall at the endpoint where the left face holds is the left one.
not : Bool → Bool
not true = false
not false = true

left-wall : ∀ {A : Set} high (left right : A) →
  compose high left right high ≡ left
left-wall true left right = refl
left-wall false left right = refl

right-wall : ∀ {A : Set} high (left right : A) →
  compose high left right (not high) ≡ right
right-wall true left right = refl
right-wall false left right = refl
