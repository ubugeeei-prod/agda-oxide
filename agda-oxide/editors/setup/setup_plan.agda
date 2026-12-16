{-# OPTIONS --safe --without-K #-}

module setup_plan where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Planning is all-or-nothing: a plan with problems carries no changes.
-- Problems and changes are modelled as lists of opaque items.
record Plan (Problem Change : Set) : Set where
  constructor plan
  field
    problems : List Problem
    changes : List Change

finish : ∀ {P C : Set} → List P → List C → Plan P C
finish [] changes = plan [] changes
finish (p ∷ ps) _ = plan (p ∷ ps) []

problems-no-changes : ∀ {P C : Set} p ps (cs : List C) →
  Plan.changes (finish {P} (p ∷ ps) cs) ≡ []
problems-no-changes p ps cs = refl

-- An owned target over an existing file that differs and that the
-- previous manifest does not record: without force it is a problem,
-- with force it is replaced after a backup.
data Decision : Set where
  write keep-backup-then-write refuse : Decision

owned : (exists differs recorded force : Bool) → Decision
owned true true false true = keep-backup-then-write
owned true true false false = refuse
owned _ _ _ _ = write

foreign-needs-force : owned true true false false ≡ refuse
foreign-needs-force = refl

forced-backs-up : owned true true false true ≡ keep-backup-then-write
forced-backs-up = refl

-- A file recorded by the previous manifest is replaced without force.
recorded-replaced : ∀ differs force → owned true differs true force ≡ write
recorded-replaced true true = refl
recorded-replaced true false = refl
recorded-replaced false true = refl
recorded-replaced false false = refl
