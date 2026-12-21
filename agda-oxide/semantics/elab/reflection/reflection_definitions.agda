{-# OPTIONS --safe --without-K #-}

module reflection_definitions where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection
  using (Term; TC; bindTC; arg; def; con; getDefinition; function; clause;
         unify; lit; nat; typeError; strErr)
open import Agda.Builtin.Equality using (_≡_; refl)

record Bundle : Set where
  constructor bundle
  field
    first second : Nat

one two : Nat
one = 1
two = 2

sample : Bundle
sample = record { second = two ; first = one }

macro
  observe : Term → TC ⊤
  observe h = bindTC (getDefinition (quote sample)) λ where
    (function (clause [] [] (con (quote bundle)
      (arg _ (def (quote one) []) ∷ arg _ (def (quote two) []) ∷ [])) ∷ [])) →
      unify h (lit (nat 1))
    _ → typeError (strErr "wrong clause" ∷ [])

read : Nat → Nat
read n = observe

witness : read 2 ≡ 1
witness = refl
