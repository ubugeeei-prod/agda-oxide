{-# OPTIONS --safe --without-K #-}

module declaration_warnings where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

------------------------------------------------------------------------
-- When a private block is useless

-- Agda's nicifier makes the declarations of a private block private. The
-- block is useless when no declaration changes: nested private blocks have
-- already made their names private, and declarations such as fixities and
-- openings declare no name.

data Declaration : Set where
  names : Declaration
  quiet : Declaration
  private′ : List Declaration → Declaration
  block : List Declaration → Declaration

_∨_ : Bool → Bool → Bool
true ∨ _ = true
false ∨ b = b

mutual
  privatizes : List Declaration → Bool
  privatizes [] = false
  privatizes (d ∷ ds) = privatizes₁ d ∨ privatizes ds

  privatizes₁ : Declaration → Bool
  privatizes₁ names = true
  privatizes₁ quiet = false
  privatizes₁ (private′ _) = false
  privatizes₁ (block ds) = privatizes ds

-- An outer private block around inner private blocks alone is useless.
nested-useless : ∀ ds es → privatizes (private′ ds ∷ private′ es ∷ []) ≡ false
nested-useless ds es = refl

-- A block that declares a name at its own level is not.
declaring-useful : ∀ ds → privatizes (names ∷ ds) ≡ true
declaring-useful ds = refl
