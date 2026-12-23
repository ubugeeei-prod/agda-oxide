{-# OPTIONS --safe --without-K #-}

module jit_trial where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

not : Bool → Bool
not true = false
not false = true

-- A trial passes the low bit of the iteration to the measured program.
argument : Nat → Bool
argument zero = false
argument (suc n) = not (argument n)

-- Every two consecutive iterations measure both branches, so one compiled
-- branch cannot stand in for the whole program.
data Covers (b : Bool) (n : Nat) : Set where
  now : argument n ≡ b → Covers b n
  next : argument (suc n) ≡ b → Covers b n

both : ∀ b n → Covers b n
both b n with argument n in eq
both true n | true = now eq
both false n | false = now eq
both true n | false = next (flip eq)
  where
  flip : argument n ≡ false → argument (suc n) ≡ true
  flip p rewrite p = refl
both false n | true = next (flip eq)
  where
  flip : argument n ≡ true → argument (suc n) ≡ false
  flip p rewrite p = refl
