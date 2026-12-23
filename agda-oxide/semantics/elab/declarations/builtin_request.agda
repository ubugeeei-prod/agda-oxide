{-# OPTIONS --safe --without-K #-}

module builtin_request where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)

-- A role is bound only while it is free, and then to the requested name.
module Binding (Name : Set) where

  data Outcome : Set where
    bound : Name → Outcome
    duplicate : Outcome

  bind : Maybe Name → Name → Outcome
  bind nothing name = bound name
  bind (just _) _ = duplicate

  bound-was-free : ∀ previous name found →
    bind previous name ≡ bound found → previous ≡ nothing
  bound-was-free nothing _ _ _ = refl
  bound-was-free (just _) _ _ ()

  bound-to-request : ∀ name found →
    bind nothing name ≡ bound found → name ≡ found
  bound-to-request _ _ refl = refl
