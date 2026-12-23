{-# OPTIONS --safe --without-K #-}

module agda_lib where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)

-- A model of how the libraries that a library depends on are found. Names
-- are numbers, and [depends] gives the names that a library depends on.

_++_ : List ℕ → List ℕ → List ℕ
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

data _∈_ (name : ℕ) : List ℕ → Set where
  here : ∀ {rest} → name ∈ (name ∷ rest)
  there : ∀ {other rest} → name ∈ rest → name ∈ (other ∷ rest)

member : ℕ → List ℕ → Bool
member name [] = false
member name (other ∷ rest) with name == other
... | true = true
... | false = member name rest

module _ (depends : ℕ → List ℕ) where

  -- The names that were found, the last one first. Fuel bounds the walk; the
  -- implementation stops because each known name is visited once.
  visit : ℕ → List ℕ → List ℕ → List ℕ
  visit zero visited _ = visited
  visit (suc fuel) visited [] = visited
  visit (suc fuel) visited (name ∷ rest) with member name visited
  ... | true = visit fuel visited rest
  ... | false = visit fuel (name ∷ visited) (depends name ++ rest)

  -- A visited name stays visited.
  kept : ∀ fuel visited queue {name} →
    name ∈ visited → name ∈ visit fuel visited queue
  kept zero visited queue found = found
  kept (suc fuel) visited [] found = found
  kept (suc fuel) visited (next ∷ rest) found with member next visited
  ... | true = kept fuel visited rest found
  ... | false = kept fuel (next ∷ visited) (depends next ++ rest) (there found)

  data Distinct : List ℕ → Set where
    [] : Distinct []
    _∷_ : ∀ {name rest} → member name rest ≡ false → Distinct rest →
      Distinct (name ∷ rest)

  -- No name is visited twice, even if libraries depend on each other.
  once : ∀ fuel visited queue →
    Distinct visited → Distinct (visit fuel visited queue)
  once zero visited queue distinct = distinct
  once (suc fuel) visited [] distinct = distinct
  once (suc fuel) visited (next ∷ rest) distinct with member next visited in new
  ... | true = once fuel visited rest distinct
  ... | false = once fuel (next ∷ visited) (depends next ++ rest) (new ∷ distinct)
