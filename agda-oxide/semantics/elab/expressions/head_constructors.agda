{-# OPTIONS --safe --without-K #-}

module head_constructors where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- What is known when an overloaded constructor is applied: the candidates
-- of the target's datatype, the candidates that the operands leave, and
-- whether later work can still determine the target.
data Target : Set where
  known later never : Target

data Candidates (A : Set) : Set where
  none : Candidates A
  one : A → Candidates A
  many : Candidates A

data Outcome (A : Set) : Set where
  checked : A → Outcome A
  postponed refused : Outcome A

module _ {A : Set} where
  fromList : List A → Candidates A
  fromList [] = none
  fromList (x ∷ []) = one x
  fromList (_ ∷ _ ∷ _) = many

  choose : Target → (visible operands : Candidates A) → Outcome A
  choose _ (one x) _ = checked x
  choose _ none _ = refused
  choose _ many (one x) = checked x
  choose later many _ = postponed
  choose known many _ = refused
  choose never many _ = refused

  -- An application waits only when several candidates are visible and the
  -- target can still become known.
  data Waits : Target → Candidates A → Set where
    waits : Waits later many

  postponed-waits : ∀ target visible operands →
    choose target visible operands ≡ postponed → Waits target visible
  postponed-waits later many none _ = waits
  postponed-waits later many many _ = waits

  -- One visible candidate is checked whatever else is known.
  single : ∀ target x operands →
    choose target (fromList (x ∷ [])) operands ≡ checked x
  single target x operands = refl
