{-# OPTIONS --safe --without-K #-}

module elab where

open import Agda.Builtin.Equality using (_≡_; refl)
open import elab_modules public using
  (Status; unseen; checking; checked; Action; start; cycle; reuse; request
  ; after; cycle-refused; reuse-stable; start-only-unseen
  ; Table; _[_↦_]; ==-refl; marked; others)

-- While a module is being checked it is marked, so a request from one of its
-- own imports is a cycle.
self-import : ∀ τ k → request ((τ [ k ↦ checking ]) k) ≡ cycle
self-import τ k rewrite marked τ k checking = refl

-- Elaboration itself is specified by the modules beside this one; this file
-- covers the session's module table.
