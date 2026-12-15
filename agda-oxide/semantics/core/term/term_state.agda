{-# OPTIONS --safe --without-K #-}

module term_state where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.List using (List; [])

-- A fork carries the selected evaluator into a fresh cache. Entries
-- below represent occupied slots, omitting the unused capacity.
data Mode : Set where
  reference projection native cached : Mode

record Cache : Set where
  constructor cache
  field
    mode : Mode
    entries : List Nat
    hits : Nat

open Cache using (mode; entries; hits)

fresh : Cache → Cache
fresh parent = cache (mode parent) [] zero

mode-preserved : ∀ parent → mode (fresh parent) ≡ mode parent
mode-preserved parent = refl

no-inherited-entries : ∀ parent → entries (fresh parent) ≡ []
no-inherited-entries parent = refl

no-inherited-hits : ∀ parent → hits (fresh parent) ≡ zero
no-inherited-hits parent = refl

fresh-idempotent : ∀ parent → fresh (fresh parent) ≡ fresh parent
fresh-idempotent parent = refl
