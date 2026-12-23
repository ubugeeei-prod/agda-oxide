{-# OPTIONS --safe --without-K #-}

module limb_arithmetic where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- [big_divmod] reads the dividend's bits from the highest. Each step doubles
-- the remainder, adds the bit, and takes the divisor away when it fits.
step : Nat → Nat → Σ Nat (λ _ → Nat) → Σ Nat (λ _ → Nat)
subtract : Bool → Nat → Nat → Nat → Σ Nat (λ _ → Nat)

step divisor bit (quotient , remainder) =
  let next = remainder * 2 + bit in
  subtract (next < divisor) divisor quotient next

subtract true _ quotient next = quotient * 2 , next
subtract false divisor quotient next = quotient * 2 + 1 , next - divisor

divmod : Nat → List Nat → Σ Nat (λ _ → Nat) → Σ Nat (λ _ → Nat)
divmod _ [] result = result
divmod divisor (bit ∷ bits) result = divmod divisor bits (step divisor bit result)

-- 22 = 3 × 7 + 1, from the bits 10110.
twenty-two : divmod 7 (1 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ []) (0 , 0) ≡ (3 , 1)
twenty-two = refl

-- A bit below the divisor leaves the quotient's new bit clear, whatever
-- the quotient so far.
keeps-small : ∀ quotient → step 7 1 (quotient , 0) ≡ (quotient * 2 , 1)
keeps-small quotient = refl
