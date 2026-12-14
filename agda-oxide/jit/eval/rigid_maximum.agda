{-# OPTIONS --safe --without-K #-}

module rigid_maximum where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

-- This fragment covers bare rigid arguments with equal identifiers.
-- Each contributes one atom at offset zero. The maximum checks for
-- overlap, then compares the atoms again when merging. The merged
-- singleton represents the left argument. Other inputs go to fallback.
data Blocks : Set where
  shared separate : Blocks

data Result : Set where
  returned : Nat → Nat → Result
  exhausted : Result

compareAtom : Blocks → Nat → (Nat → Result) → Result
compareAtom shared fuel next = next fuel
compareAtom separate zero next = exhausted
compareAtom separate (suc fuel) next = next fuel

ordinary : Blocks → Nat → Nat → Result
ordinary b left fuel =
  compareAtom b fuel (λ remaining → compareAtom b remaining (returned left))

guarded : Blocks → Nat → Nat → Result
guarded shared left fuel = returned left fuel
guarded separate left fuel = ordinary separate left fuel

preserves : ∀ b left fuel → guarded b left fuel ≡ ordinary b left fuel
preserves shared left fuel = refl
preserves separate left fuel = refl

-- Equality of identifiers cannot justify removing either comparison.
one-step : ∀ k → guarded separate k 1 ≡ exhausted
one-step k = refl

two-steps : ∀ k n → guarded separate k (suc (suc n)) ≡ returned k n
two-steps k n = refl

-- Sharing a guard does not move or reuse an evaluator result. The next
-- use takes the remaining fuel after arbitrary intervening work.
twice : (Nat → Result) → (Nat → Nat) → Nat → Result
twice run between fuel with run fuel
... | exhausted = exhausted
... | returned _ rest = run (between rest)

two-uses : ∀ b left between fuel →
           twice (guarded b left) between fuel ≡ twice (ordinary b left) between fuel
two-uses shared left between fuel = refl
two-uses separate left between fuel = refl
