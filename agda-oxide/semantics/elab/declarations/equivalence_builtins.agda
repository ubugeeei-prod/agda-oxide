{-# OPTIONS --safe --without-K #-}

module equivalence_builtins where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)

-- The owning module is compared with its embedded source. Every other module
-- must pass both the type check and the check for a usable function.
accepted : (owner verbatim typed usable : Bool) → Bool
accepted true verbatim _ _ = verbatim
accepted false _ true usable = usable
accepted false _ false _ = false

data Evidence : Bool → Bool → Bool → Bool → Set where
  embedded : ∀ {typed usable} → Evidence true true typed usable
  checked : ∀ {verbatim} → Evidence false verbatim true true

accepted-has-evidence : ∀ owner verbatim typed usable →
  accepted owner verbatim typed usable ≡ true →
  Evidence owner verbatim typed usable
accepted-has-evidence true true _ _ _ = embedded
accepted-has-evidence true false _ _ ()
accepted-has-evidence false _ true true _ = checked
accepted-has-evidence false _ true false ()
accepted-has-evidence false _ false _ ()
