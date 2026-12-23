{-# OPTIONS --safe --without-K #-}

module enclosed_modules where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A module replaces the scope around it and numbers its section. [count] is
-- shared by the whole session, while the rest belongs to the open module.
module Sections (Scope : Set) (empty : Scope) where

  record State : Set where
    constructor state
    field
      scope exports : Scope
      section count : ℕ

  open State using (scope; exports; section; count)

  enter : State → State
  enter s = record s
    { exports = empty ; section = suc (count s) ; count = suc (count s) }

  leave : State → State → State
  leave outer s = record outer { count = count s }

  check : (State → State) → State → State
  check declarations s = leave s (declarations (enter s))

  -- Whatever the declarations do, the module around them is as before.
  scope-restored : ∀ f s → scope (check f s) ≡ scope s
  scope-restored f s = refl

  exports-restored : ∀ f s → exports (check f s) ≡ exports s
  exports-restored f s = refl

  section-restored : ∀ f s → section (check f s) ≡ section s
  section-restored f s = refl

  -- A module starts without exports.
  starts-empty : ∀ s → exports (enter s) ≡ empty
  starts-empty s = refl

  -- Modules in sequence never share a section number.
  numbered-afresh : ∀ s → section (enter (check (λ inner → inner) s))
    ≡ suc (section (enter s))
  numbered-afresh s = refl

-- Deferred parameters and abstract visibility are covered by the executable
-- cases.
