{-# OPTIONS --safe --without-K #-}

module interaction where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of how the infoview selects published diagnostics: a position
-- selects a diagnostic whose range contains it, both ends included, and
-- how a goal's context is bounded to its innermost entries.
-- lsp_interaction_test.ml checks the native replies; this model does not
-- prove them.

_≤_ : Nat → Nat → Bool
zero ≤ n = true
suc m ≤ zero = false
suc m ≤ suc n = m ≤ n

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

contains : Nat → Nat → Nat → Bool
contains first last position = (first ≤ position) ∧ (position ≤ last)

≤-refl : ∀ n → (n ≤ n) ≡ true
≤-refl zero = refl
≤-refl (suc n) = ≤-refl n

-- A cursor at either end of a range is inside it.
at-start : ∀ first last → (first ≤ last) ≡ true → contains first last first ≡ true
at-start first last p rewrite ≤-refl first = p

at-end : ∀ first last → (first ≤ last) ≡ true → contains first last last ≡ true
at-end first last p rewrite p | ≤-refl last = refl

drop : {A : Set} → Nat → List A → List A
drop zero xs = xs
drop (suc n) [] = []
drop (suc n) (_ ∷ xs) = drop n xs

length : {A : Set} → List A → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)

_∸_ : Nat → Nat → Nat
m ∸ zero = m
zero ∸ suc n = zero
suc m ∸ suc n = m ∸ n

-- Bounding keeps the innermost entries: a context within the bound is kept.
bounded : {A : Set} → Nat → List A → List A
bounded limit context = drop (length context ∸ limit) context

∸-zero : ∀ m n → (m ≤ n) ≡ true → (m ∸ n) ≡ zero
∸-zero zero zero p = refl
∸-zero zero (suc n) p = refl
∸-zero (suc m) (suc n) p = ∸-zero m n p

within : {A : Set} → ∀ limit (context : List A) →
         (length context ≤ limit) ≡ true → bounded limit context ≡ context
within limit context p rewrite ∸-zero (length context) limit p = refl
