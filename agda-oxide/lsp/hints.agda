{-# OPTIONS --safe --without-K #-}

module hints where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of a declaration's code lens: open goals are named before
-- errors, because the published diagnostics report every goal as an
-- error, and a declaration without either checks. interaction_test.ml
-- checks the native lenses; this model does not prove them.

data Status : Set where
  goals : Nat → Status
  fails : Status
  checks : Status

status : (holes errors : Nat) → Status
status (suc h) errors = goals (suc h)
status zero (suc e) = fails
status zero zero = checks

-- A goal's own error never hides the goal.
goal-first : ∀ h e → status (suc h) e ≡ goals (suc h)
goal-first h e = refl

-- Only a declaration without goals and errors checks.
clean : status zero zero ≡ checks
clean = refl

-- A hint label longer than the bound keeps its first characters and ends
-- in an ellipsis, so it never exceeds the bound. hints_test.ml checks the
-- native labels.
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

length : {A : Set} → List A → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)

-- [cut n xs] with [n] the bound less one: room for the ellipsis.
cut : {A : Set} → A → Nat → List A → List A
cut e n [] = []
cut e zero (_ ∷ _) = e ∷ []
cut e (suc n) (x ∷ xs) = x ∷ cut e n xs

bounded : {A : Set} (e : A) (n : Nat) (xs : List A) → length (cut e n xs) ≤ suc n
bounded e n [] = z≤n
bounded e zero (_ ∷ _) = s≤s z≤n
bounded e (suc n) (x ∷ xs) = s≤s (bounded e n xs)

