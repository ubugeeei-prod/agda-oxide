{-# OPTIONS --safe --without-K #-}

module replayed_holes where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

module _ {Value : Set} where

  _++_ : List Value → List Value → List Value
  [] ++ outer = outer
  (value ∷ inner) ++ outer = value ∷ (inner ++ outer)

  length : List Value → ℕ
  length [] = zero
  length (_ ∷ values) = suc (length values)

  at : List Value → ℕ → Maybe Value
  at [] _ = nothing
  at (value ∷ _) zero = just value
  at (_ ∷ values) (suc index) = at values index

  -- A clause's context: aliases of the fields, the fields, the scrutinee and
  -- the original context.
  clause : List Value → Value → List Value → List Value
  clause fields scrutinee outer = fields ++ (fields ++ (scrutinee ∷ outer))

  -- The hole's own context has only the fields.
  hole : List Value → List Value → List Value
  hole fields outer = fields ++ outer

  data _<_ : ℕ → ℕ → Set where
    z<s : ∀ {n} → zero < suc n
    s<s : ∀ {m n} → m < n → suc m < suc n

  inside : ∀ fields outer other index → index < length fields →
    at (fields ++ outer) index ≡ at (fields ++ other) index
  inside (_ ∷ _) outer other zero _ = refl
  inside (_ ∷ fields) outer other (suc index) (s<s below) =
    inside fields outer other index below

  -- So a solution that projects a field means the same in the clause.
  replayed : ∀ fields scrutinee outer index → index < length fields →
    at (clause fields scrutinee outer) index ≡ at (hole fields outer) index
  replayed fields scrutinee outer =
    inside fields (fields ++ (scrutinee ∷ outer)) outer
