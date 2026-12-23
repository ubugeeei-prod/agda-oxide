{-# OPTIONS --safe --without-K #-}

module instances_sources where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- The sources of candidates are visited in turn: locals, generalized
-- variables, scoped instances and registered instances. A type that is not
-- known yet makes the whole search wait, whichever source it comes from, so
-- that no choice is made from an incomplete list.
module Sources (Candidate : Set) where

  data Item : Set where
    fits : Candidate → Item
    other unknown : Item

  record State : Set where
    constructor state
    field
      found : List Candidate
      waiting : Bool

  visit : State → Item → State
  visit (state found waiting) (fits c) = state (c ∷ found) waiting
  visit s other = s
  visit (state found _) unknown = state found true

  collect : State → List Item → State
  collect s [] = s
  collect s (item ∷ items) = collect (visit s item) items

  answer : State → Maybe (List Candidate)
  answer (state found true) = nothing
  answer (state found false) = just found

  _++_ : List Item → List Item → List Item
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  -- Sources can be visited one after another with a shared state.
  collect-++ : ∀ s xs ys → collect s (xs ++ ys) ≡ collect (collect s xs) ys
  collect-++ s [] ys = refl
  collect-++ s (x ∷ xs) ys = collect-++ (visit s x) xs ys

  stays-waiting : ∀ found items →
    answer (collect (state found true) items) ≡ nothing
  stays-waiting found [] = refl
  stays-waiting found (fits c ∷ items) = stays-waiting (c ∷ found) items
  stays-waiting found (other ∷ items) = stays-waiting found items
  stays-waiting found (unknown ∷ items) = stays-waiting found items

  -- One unknown type anywhere is enough.
  waits : ∀ s xs ys → answer (collect s (xs ++ (unknown ∷ ys))) ≡ nothing
  waits s [] ys = stays-waiting (State.found s) ys
  waits s (x ∷ xs) ys = waits (visit s x) xs ys
