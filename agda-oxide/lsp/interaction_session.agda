{-# OPTIONS --safe --without-K #-}

module interaction_session where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of the commands waiting for the client to apply their edits: a
-- reply completes the command recorded under its id, once, and an unknown
-- id completes nothing. interaction_test.ml checks the native exchange;
-- this model does not prove it.

record Pending (Id Command : Set) : Set where
  constructor pending
  field
    id : Id
    command : Command

data Same : Set where
  yes no : Same

module Table {Id Command : Set} where

  data Found : Set where
    found : Command → List (Pending Id Command) → Found
    missing : Found

  -- The waiting command for a reply, and the table without it.
  take : (Id → Id → Same) → Id → List (Pending Id Command) → Found
  take eq reply [] = missing
  take eq reply (pending i c ∷ rest) with eq reply i
  ... | yes = found c rest
  ... | no with take eq reply rest
  ...   | found c′ rest′ = found c′ (pending i c ∷ rest′)
  ...   | missing = missing

  -- An empty table answers no reply.
  nothing-waits : ∀ eq reply → take eq reply [] ≡ missing
  nothing-waits eq reply = refl

  -- The most recent command for an id is completed first.
  first-wins : ∀ eq reply c rest → eq reply reply ≡ yes →
               take eq reply (pending reply c ∷ rest) ≡ found c rest
  first-wins eq reply c rest p rewrite p = refl
