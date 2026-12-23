{-# OPTIONS --safe --without-K #-}

module generalized_records where

open import Agda.Builtin.Equality using (_≡_; refl)

-- Two points that agree at each projection are equal, by eta. A record
-- with one more field needs one more equation.
record Pointed : Set₁ where
  constructor pointed
  field
    carrier : Set
    point : carrier

open Pointed using (carrier; point)

transport : ∀ {A B : Set} → A ≡ B → A → B
transport refl x = x

identify : (p q : Pointed) (same : carrier p ≡ carrier q) →
           transport same (point p) ≡ point q → p ≡ q
identify (pointed A x) (pointed .A .x) refl refl = refl

-- The parameters then agree in every family over the record.
families : (F : Pointed → Set) (p q : Pointed) → p ≡ q → F p → F q
families F p .p refl x = x
