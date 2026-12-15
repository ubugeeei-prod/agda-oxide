{-# OPTIONS --safe --without-K #-}

module expression_systems where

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

-- A point in the union may carry either face witness. The branches
-- cannot inspect their proof arguments. The intersection condition is
-- necessary and sufficient for the result to ignore this choice.
module Union (P Q A : Set) (u : .(_ : P) → A) (v : .(_ : Q) → A) where
  data Covered : Set where
    left : P → Covered
    right : Q → Covered

  select : Covered → A
  select (left p) = u p
  select (right q) = v q

  Agrees : Set
  Agrees = (p : P) (q : Q) → u p ≡ v q

  Independent : Set
  Independent = (x y : Covered) → select x ≡ select y

  reverse : ∀ {a b : A} → a ≡ b → b ≡ a
  reverse refl = refl

  sufficient : Agrees → Independent
  sufficient sides (left p) (left r) = refl
  sufficient sides (right q) (right s) = refl
  sufficient sides (left p) (right q) = sides p q
  sufficient sides (right q) (left p) = reverse (sides p q)

  necessary : Independent → Agrees
  necessary same p q = same (left p) (right q)
