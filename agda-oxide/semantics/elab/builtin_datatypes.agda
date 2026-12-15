{-# OPTIONS --safe --without-K #-}

module builtin_datatypes where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

-- Count the constructor binders after the EQUALITY parameters. If there
-- is a single binder, its domain must reference the preceding variable.
fits : Nat → Bool → Bool
fits zero _ = true
fits (suc zero) domain-matches = domain-matches
fits (suc (suc _)) _ = false

data Admitted (parameters : Nat) : Nat → Bool → Set where
  no-argument : ∀ {domain} → Admitted parameters parameters domain
  one-argument : Admitted parameters (suc parameters) true

arity-bound : ∀ parameters arguments domain → fits arguments domain ≡ true →
  Admitted parameters (arguments + parameters) domain
arity-bound parameters zero domain _ = no-argument
arity-bound parameters (suc zero) true _ = one-argument
arity-bound parameters (suc zero) false ()
arity-bound parameters (suc (suc _)) domain ()
