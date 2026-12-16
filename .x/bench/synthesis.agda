{-# OPTIONS --safe --without-K #-}
module synthesis where

-- A model of the summary in synthesis.ml: a goal counts as filled when its
-- list of checked fills is not empty. The proof shows that the count never
-- exceeds the number of goals. Timing and the Agda processes are outside
-- the model.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

step : ∀ {m n} → m ≤ n → m ≤ suc n
step z≤n = z≤n
step (s≤s below) = s≤s (step below)

filled : ∀ {A : Set} → List A → Bool
filled [] = false
filled (x ∷ xs) = true

count : ∀ {A : Set} → List (List A) → Nat
count [] = zero
count (fills ∷ rest) with filled fills
... | true = suc (count rest)
... | false = count rest

length : ∀ {A : Set} → List A → Nat
length [] = zero
length (x ∷ xs) = suc (length xs)

bounded : ∀ {A : Set} (goals : List (List A)) → count goals ≤ length goals
bounded [] = z≤n
bounded (fills ∷ rest) with filled fills
... | true = s≤s (bounded rest)
... | false = step (bounded rest)
