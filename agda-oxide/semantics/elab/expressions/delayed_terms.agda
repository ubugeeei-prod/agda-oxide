{-# OPTIONS --safe --without-K --guardedness #-}

module delayed_terms where

open import Agda.Builtin.Equality using (_≡_; refl)

record Delayed (A : Set) : Set where
  coinductive
  field force : A
open Delayed using (force)

-- A suspension over a context is a definition by copatterns whose arguments
-- are the variables of the context.
delay : {Context A : Set} → (Context → A) → Context → Delayed A
force (delay body context) = body context

-- Forcing the suspension gives the written body in the same context.
force-delay : {Context A : Set} (body : Context → A) (context : Context) →
  force (delay body context) ≡ body context
force-delay body context = refl
