{-# OPTIONS --safe --without-K #-}

module rename_calls where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import rename using (invert; _⟨_⟩; invert-sound)

-- Model a retained call with variable arguments. The head stays fixed.
-- Every argument must fit the same inverse and the remaining budget.
cons? : Maybe Nat → Maybe (List Nat) → Maybe (List Nat)
cons? (just x) (just xs) = just (x ∷ xs)
cons? _ _ = nothing

copy : Nat → List Nat → List Nat → Maybe (List Nat)
copy fuel σ [] = just []
copy zero σ (x ∷ xs) = nothing
copy (suc fuel) σ (x ∷ xs) = cons? (invert σ x) (copy fuel σ xs)

restore : List Nat → List Nat → Maybe (List Nat)
restore σ [] = just []
restore σ (i ∷ is) = cons? (σ ⟨ i ⟩) (restore σ is)

round-trip : ∀ fuel σ xs is → copy fuel σ xs ≡ just is → restore σ is ≡ just xs
round-trip fuel σ [] .[] refl = refl
round-trip (suc fuel) σ (x ∷ xs) is eq
  with invert σ x in head | copy fuel σ xs in tail
round-trip (suc fuel) σ (x ∷ xs) .(i ∷ js) refl | just i | just js
  rewrite invert-sound σ x i head | round-trip fuel σ xs js tail = refl

wide : List Nat
wide = 4 ∷ 3 ∷ 2 ∷ 1 ∷ 0 ∷ []

reordered : copy 5 wide wide ≡ just (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ [])
reordered = refl

exhausted : copy 4 wide wide ≡ nothing
exhausted = refl

escaping : copy 5 (4 ∷ 3 ∷ 2 ∷ 1 ∷ []) wide ≡ nothing
escaping = refl
