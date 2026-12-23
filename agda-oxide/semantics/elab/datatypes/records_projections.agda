{-# OPTIONS --safe --without-K #-}

module records_projections where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

length : ∀ {A : Set} → List A → Nat
length [] = zero
length (x ∷ xs) = suc (length xs)

-- The case tree of a projection binds the parameters and the receiver, and
-- projects from the innermost variable.
data Tree : Set where
  bind : Tree → Tree
  project-innermost : Tree

binds : Nat → Tree → Tree
binds zero tree = tree
binds (suc count) tree = bind (binds count tree)

module Evaluation {Value : Set} (project : Value → Value) (stuck : Value) where
  innermost : List Value → Value
  innermost [] = stuck
  innermost (value ∷ _) = project value

  apply : Tree → List Value → List Value → Value
  apply (bind tree) env [] = stuck
  apply (bind tree) env (argument ∷ arguments) =
    apply tree (argument ∷ env) arguments
  apply project-innermost env arguments = innermost env

  snoc : List Value → Value → List Value
  snoc [] value = value ∷ []
  snoc (x ∷ xs) value = x ∷ snoc xs value

  -- Whatever the parameters are, the projection reads only the receiver.
  projects-receiver : ∀ env parameters receiver →
    apply (binds (suc (length parameters)) project-innermost) env
      (snoc parameters receiver)
      ≡ project receiver
  projects-receiver env [] receiver = refl
  projects-receiver env (parameter ∷ parameters) receiver =
    projects-receiver (parameter ∷ env) parameters receiver

  -- Without the receiver the application waits.
  waits-for-receiver : ∀ env parameters →
    apply (binds (suc (length parameters)) project-innermost) env parameters
      ≡ stuck
  waits-for-receiver env [] = refl
  waits-for-receiver env (parameter ∷ parameters) =
    waits-for-receiver (parameter ∷ env) parameters
