{-# OPTIONS --safe --without-K #-}

module builtin_bindings where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)

-- A duplicate in the local interface is always a diagnostic. A library
-- module can signal an inherited duplicate to its session separately.
data Outcome : Set where
  bind diagnostic inherited : Outcome

once : (own session library : Bool) → Outcome
once true _ _ = diagnostic
once false true false = diagnostic
once false true true = inherited
once false false _ = bind

local-precedence : ∀ session library → once true session library ≡ diagnostic
local-precedence session library = refl

data Fresh : Bool → Bool → Set where
  absent : Fresh false false

bind-only-fresh : ∀ own session library →
  once own session library ≡ bind → Fresh own session
bind-only-fresh true _ _ ()
bind-only-fresh false true false ()
bind-only-fresh false true true ()
bind-only-fresh false false _ _ = absent
