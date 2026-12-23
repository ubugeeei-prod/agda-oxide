{-# OPTIONS --safe --without-K #-}

module clause_captures where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _<_)

-- A clause mentions variables by their slots. The enclosing scope owns the
-- slots below [prefix]; the clause itself binds the others.
keep : Bool → Nat → List Nat → List Nat
keep true slot found = slot ∷ found
keep false _ found = found

captures : Nat → List Nat → List Nat
captures prefix [] = []
captures prefix (slot ∷ slots) =
  keep (slot < prefix) slot (captures prefix slots)

data All-below (prefix : Nat) : List Nat → Set where
  [] : All-below prefix []
  _∷_ : ∀ {slot slots} →
    (slot < prefix) ≡ true → All-below prefix slots →
    All-below prefix (slot ∷ slots)

keep-below : ∀ {prefix slot found} (below : Bool) → (slot < prefix) ≡ below →
  All-below prefix found → All-below prefix (keep below slot found)
keep-below true proof found = proof ∷ found
keep-below false _ found = found

-- Only enclosing variables are captured,
captures-below : ∀ prefix slots → All-below prefix (captures prefix slots)
captures-below prefix [] = []
captures-below prefix (slot ∷ slots) =
  keep-below (slot < prefix) refl (captures-below prefix slots)

-- and a definition without an enclosing scope captures nothing.
no-scope : ∀ slots → captures 0 slots ≡ []
no-scope [] = refl
no-scope (zero ∷ slots) = no-scope slots
no-scope (suc _ ∷ slots) = no-scope slots
