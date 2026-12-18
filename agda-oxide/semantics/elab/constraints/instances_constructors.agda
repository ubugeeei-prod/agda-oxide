{-# OPTIONS --safe --without-K #-}

module instances_constructors where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A fit accounts for each constructor field. Hidden fields may be
-- inserted anywhere. Written explicit arguments consume the prefix of
-- the visible fields, and the expected function type consumes the rest.
-- This specification only models the arity filter in instance trials.
data Fits : Nat → Nat → Nat → Set where
  done : Fits zero zero zero
  hidden : ∀ {w r f} → Fits w r f → Fits w r (suc f)
  written : ∀ {w r f} → Fits w r f → Fits (suc w) r (suc f)
  remaining : ∀ {r f} → Fits zero r f → Fits zero (suc r) (suc f)

enough : Nat → Nat → Bool
enough zero _ = true
enough (suc _) zero = false
enough (suc n) (suc m) = enough n m

extra-field : ∀ n m → enough n m ≡ true → enough n (suc m) ≡ true
extra-field zero _ _ = refl
extra-field (suc _) zero ()
extra-field (suc n) (suc m) p = extra-field n m p

-- An arity rejection rules out every placement of hidden fields.
preserve-fit : ∀ {w r f} → Fits w r f → enough (w + r) f ≡ true
preserve-fit done = refl
preserve-fit (hidden {w} {r} {f} fit) = extra-field (w + r) f (preserve-fit fit)
preserve-fit (written fit) = preserve-fit fit
preserve-fit (remaining fit) = preserve-fit fit

saturated : enough (1 + 1) 1 ≡ false
saturated = refl
