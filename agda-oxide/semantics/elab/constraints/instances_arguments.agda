{-# OPTIONS --safe --without-K #-}

module instances_arguments where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

-- An argument of a goal is open, or its head is known.
data Argument : Set where
  hole : ℕ → Argument
  constructed : ℕ → Argument → Argument

data Head : Set where
  unknown : Head
  known : ℕ → Head

head : Argument → Head
head (hole _) = unknown
head (constructed c _) = known c

rigid : Argument → Bool
rigid (hole _) = false
rigid (constructed _ _) = true

solve : (ℕ → Argument) → Argument → Argument
solve σ (hole m) = σ m
solve σ (constructed c field′) = constructed c (solve σ field′)

-- A constructor fixes the head even if some of its fields are open: no
-- solution can change which candidates its class admits.
stable : ∀ σ argument → rigid argument ≡ true →
         head (solve σ argument) ≡ head argument
stable σ (hole _) ()
stable σ (constructed c _) _ = refl
