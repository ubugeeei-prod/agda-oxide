{-# OPTIONS --safe --without-K #-}

module metas_conformance where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- A family is known by its level, or is a function to a family.
data Type : Set where
  universe : ℕ → Type
  function : Type → Type

-- A solution shows its type, except that a lambda must be opened first.
data Solution : Type → Set where
  known : ∀ {t} → Solution t
  lambda : ∀ {t} → Solution t → Solution (function t)

same : ℕ → ℕ → Bool
same zero zero = true
same (suc m) (suc n) = same m n
same _ _ = false

agree : Type → Type → Bool
agree (universe m) (universe n) = same m n
agree (function s) (function t) = agree s t
agree _ _ = false

conform : ∀ {t} → Solution t → Type → Bool
conform (known {t}) expected = agree t expected
conform (lambda body) (function expected) = conform body expected
conform (lambda body) (universe _) = false

same-sound : ∀ m n → same m n ≡ true → m ≡ n
same-sound zero zero eq = refl
same-sound (suc m) (suc n) eq rewrite same-sound m n eq = refl

agree-sound : ∀ s t → agree s t ≡ true → s ≡ t
agree-sound (universe m) (universe n) eq rewrite same-sound m n eq = refl
agree-sound (function s) (function t) eq rewrite agree-sound s t eq = refl

-- Examining the body under the bound variable determines the whole type.
sound : ∀ {t} (s : Solution t) expected → conform s expected ≡ true →
        t ≡ expected
sound (known {t}) expected eq = agree-sound t expected eq
sound (lambda body) (function expected) eq
  rewrite sound body expected eq = refl
