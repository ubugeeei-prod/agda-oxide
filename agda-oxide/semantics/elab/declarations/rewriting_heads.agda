{-# OPTIONS --safe --without-K #-}

module rewriting_heads where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- Slots count from the outside of a telescope. Binding another
-- argument does not renumber an earlier slot.
data Tree : Set where
  bind : Tree → Tree
  split : Nat → Tree
  other : Tree

first : Tree → Maybe Nat
first (bind rest) = first rest
first (split slot) = just slot
first other = nothing

prefix : Nat → Tree → Tree
prefix zero tree = tree
prefix (suc n) tree = bind (prefix n tree)

first-prefix : ∀ n tree → first (prefix n tree) ≡ first tree
first-prefix zero tree = refl
first-prefix (suc n) tree = first-prefix n tree

-- A projection may only inspect its principal argument. Unknown
-- trees leave the candidate open for the remaining checks.
data Candidate (principal : Nat) : Maybe Nat → Set where
  unknown : Candidate principal nothing
  matches : Candidate principal (just principal)

principal-split : ∀ n slot principal →
  Candidate principal (first (prefix n (split slot))) → slot ≡ principal
principal-split zero slot .slot matches = refl
principal-split (suc n) slot principal evidence =
  principal-split n slot principal evidence

-- With n captured arguments a split on slot n waits for the fresh
-- argument. This describes the tree shape only, independent of eta.
fresh-split : ∀ n → first (prefix n (bind (split n))) ≡ just n
fresh-split n = first-prefix n (bind (split n))
