{-# OPTIONS --safe --without-K #-}

module glue where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A direct endpoint path observes two branch bodies and a list of
-- inputs. Names represent values. The unused part of the dependent line
-- can vary even when all the inputs needed by the continuation agree.
data Inputs : Set where
  empty : Inputs
  push : Nat → Inputs → Inputs

read : (Nat → Nat) → Inputs → Inputs
read env empty = empty
read env (push slot more) = push (env slot) (read env more)

data Line : Set where
  build : Nat → Nat → Inputs → Nat → Line

data Outcome : Set where
  returned blocked : Nat → Nat → Outcome
  exhausted : Outcome

-- The continuation still owns both projections, the movement of the
-- current base, any blocker and all subsequent resource failures.
Continue : Set
Continue = Nat → Nat → Inputs → Nat → Nat → Outcome

spend : Nat → Nat → (Nat → Outcome) → Outcome
spend zero fuel k = k fuel
spend (suc work) zero k = exhausted
spend (suc work) (suc fuel) k = spend work fuel k

ordinary : Nat → Nat → Line → Nat → Continue → Outcome
ordinary work fuel (build l r inputs unused) base k =
  spend work fuel (k l r inputs base)

-- A successful guard witnesses the original opening's exact cost and
-- sufficient depth. The input relation includes the base level and type.
-- Proving that a live execution earns these witnesses is outside this model.
preserves :
  ∀ (work remaining l r unused base : Nat) (env : Nat → Nat)
    (slots inputs : Inputs) (k : Continue) →
  read env slots ≡ inputs →
  ordinary work (work + remaining) (build l r inputs unused) base k ≡
  k l r (read env slots) base remaining
preserves zero n l r u b env slots .(read env slots) k refl = refl
preserves (suc w) n l r u b env slots xs k eq =
  preserves w n l r u b env slots xs k eq
