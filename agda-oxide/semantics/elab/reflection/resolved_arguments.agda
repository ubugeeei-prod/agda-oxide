{-# OPTIONS --safe --without-K #-}

module resolved_arguments where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- The syntax of a natural, where a numeral and its successors differ.
data Written : Set where
  literal : ℕ → Written
  successor : Written → Written

value : Written → ℕ
value (literal n) = n
value (successor term) = suc (value term)

-- The syntax a metaprogram sees: a numeral is withheld with its value.
data Shown : Set where
  withheld : ℕ → Shown
  successor : Shown → Shown

show : Written → Shown
show (literal n) = withheld n
show (successor term) = successor (show term)

unquoted : Shown → ℕ
unquoted (withheld n) = n
unquoted (successor term) = suc (unquoted term)

-- Two spellings can stand for one value, so the value does not say which
-- one was written.
spellings : value (literal 1) ≡ value (successor (literal 0))
spellings = refl

-- Unquoting what is shown still gives the value of the operand.
preserved : ∀ term → unquoted (show term) ≡ value term
preserved (literal n) = refl
preserved (successor term) rewrite preserved term = refl
