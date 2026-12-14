{-# OPTIONS --safe --without-K #-}

module schedule where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import admission using (admit; beats; covers; total)

-- Group the chosen offers by emitted function. Charge each nonempty
-- group once, then test the batch using only the remaining surpluses.
surplus : Nat → Nat → Nat
surplus gain zero = gain
surplus zero (suc cost) = zero
surplus (suc gain) (suc cost) = surplus gain cost

once : ∀ gain price fixed →
       beats (surplus gain price) fixed ≡ beats gain (price + fixed)
once gain zero fixed = refl
once zero (suc price) fixed = refl
once (suc gain) (suc price) fixed = once gain price fixed

share : ∀ xs price fixed →
        beats (surplus (total xs) price) fixed ≡ admit xs (price + fixed)
share xs price fixed rewrite covers xs (price + fixed) =
  once (total xs) price fixed
