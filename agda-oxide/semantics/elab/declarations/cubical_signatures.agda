{-# OPTIONS --safe --without-K #-}

module cubical_signatures where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)

-- An embedded declaration needs both its module name and its exact source.
embedded : (name source : Bool) → Bool
embedded true source = source
embedded false _ = false

data Verbatim : Bool → Bool → Set where
  verbatim : Verbatim true true

embedded-is-verbatim : ∀ name source →
  embedded name source ≡ true → Verbatim name source
embedded-is-verbatim true true _ = verbatim
embedded-is-verbatim true false ()
embedded-is-verbatim false _ ()
