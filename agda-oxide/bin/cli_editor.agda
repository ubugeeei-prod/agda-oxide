{-# OPTIONS --safe --without-K #-}

module cli_editor where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The status of a command over several editors: any failed write or
-- editor command gives 4, otherwise any refused plan gives 1, otherwise 0.
data Outcome : Set where
  changed unchanged planned refused failed : Outcome

data Summary : Set where
  ok refusal failure : Summary

combine : Summary → Outcome → Summary
combine failure _ = failure
combine _ failed = failure
combine refusal _ = refusal
combine ok refused = refusal
combine ok _ = ok

summary : List Outcome → Summary
summary [] = ok
summary (o ∷ os) = combine (summary os) o

status : Summary → Nat
status ok = 0
status refusal = 1
status failure = 4

failure-wins : ∀ os → status (summary (failed ∷ os)) ≡ 4
failure-wins os with summary os
... | ok = refl
... | refusal = refl
... | failure = refl

all-unchanged : status (summary (unchanged ∷ changed ∷ [])) ≡ 0
all-unchanged = refl

-- Uninstalling never guesses: a request without an editor is a usage error.
data Request : Set where
  uninstall : List Nat → Request

accepted : Request → Maybe Request
accepted (uninstall []) = nothing
accepted (uninstall (e ∷ es)) = just (uninstall (e ∷ es))

uninstall-needs-editor : accepted (uninstall []) ≡ nothing
uninstall-needs-editor = refl
