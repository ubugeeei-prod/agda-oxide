{-# OPTIONS --safe --without-K #-}

module quotation_variables where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- A variable slot contributes one index in both contexts. A value
-- introduced by a clause takes a runtime slot but no reflected index.
data Slot : Set where
  bound defined : Slot

advance : Maybe ℕ → Maybe ℕ
advance nothing = nothing
advance (just i) = just (suc i)

runtime : List Slot → ℕ → Maybe ℕ
runtime [] i = nothing
runtime (bound ∷ xs) zero = just zero
runtime (bound ∷ xs) (suc i) = advance (runtime xs i)
runtime (defined ∷ xs) i = advance (runtime xs i)

reflected : List Slot → ℕ
reflected [] = zero
reflected (bound ∷ xs) = suc (reflected xs)
reflected (defined ∷ xs) = reflected xs

width : List Slot → ℕ
width [] = zero
width (_ ∷ xs) = suc (width xs)

-- Looking up the reflected index of the next variable returns its
-- original slot, even across an arbitrary prefix of definitions.
before : List Slot → List Slot → List Slot
before [] tail = bound ∷ tail
before (x ∷ xs) tail = x ∷ before xs tail

round-trip : ∀ xs tail →
  runtime (before xs tail) (reflected xs) ≡ just (width xs)
round-trip [] tail = refl
round-trip (bound ∷ xs) tail rewrite round-trip xs tail = refl
round-trip (defined ∷ xs) tail rewrite round-trip xs tail = refl
