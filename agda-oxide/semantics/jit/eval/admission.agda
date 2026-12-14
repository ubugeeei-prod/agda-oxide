{-# OPTIONS --safe --without-K #-}

module admission where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

-- Offers have already paid their individual costs. A batch must beat
-- the remaining fixed cost strictly, including on the very last site.
beats : Nat → Nat → Bool
beats zero _ = false
beats (suc gain) zero = true
beats (suc gain) (suc cost) = beats gain cost

total : List Nat → Nat
total [] = zero
total (x ∷ xs) = x + total xs

-- Consume an offer without summing all savings. Stop as soon as an
-- offer exceeds the remaining charge. A tie still needs another offer.
pay : Nat → Nat → (Nat → Bool) → Bool
pay zero cost next = next cost
pay (suc x) zero next = true
pay (suc x) (suc cost) next = pay x cost next

admit : List Nat → Nat → Bool
admit [] cost = false
admit (x ∷ xs) cost = pay x cost (admit xs)

step : ∀ x cost (xs : List Nat) →
       (∀ c → admit xs c ≡ beats (total xs) c) →
       pay x cost (admit xs) ≡ beats (x + total xs) cost
step zero cost xs ih = ih cost
step (suc x) zero xs ih = refl
step (suc x) (suc cost) xs ih = step x cost xs ih

-- This specifies the fixed-cost test for any selected subset. It does
-- not model profile prediction, ranking, or machine integer bounds.
covers : ∀ xs cost → admit xs cost ≡ beats (total xs) cost
covers [] cost = refl
covers (x ∷ xs) cost = step x cost xs (covers xs)
