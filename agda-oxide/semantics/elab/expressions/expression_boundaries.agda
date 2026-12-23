{-# OPTIONS --safe --without-K #-}

module expression_boundaries where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)

-- A path body has to agree with the prescribed values at both ends.
-- Model only this pair of obligations on two abstract endpoints.
module Boundary (A : Set) (x y : A) where
  record Fits (body : Bool → A) : Set where
    constructor ends
    field
      left : body false ≡ x
      right : body true ≡ y

  endpoints : Bool → A
  endpoints false = x
  endpoints true = y

  fits : Fits endpoints
  fits = ends refl refl

  agrees : ∀ body → Fits body → ∀ i → body i ≡ endpoints i
  agrees body (ends left right) false = left
  agrees body (ends left right) true = right

  constant-forces-equality : Fits (λ _ → x) → x ≡ y
  constant-forces-equality (ends _ right) = right
