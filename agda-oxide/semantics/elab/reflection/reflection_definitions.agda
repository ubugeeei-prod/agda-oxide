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

open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Reflection
  using (withReduceDefs; reduce; arg-info; visible; modality; relevant; quantity-ω)

macro
  project : Term → TC ⊤
  project h =
    bindTC (withReduceDefs (true , (quote Bundle.second ∷ []))
      (reduce (def (quote Bundle.second)
        (explicit (con (quote bundle)
          (explicit (def (quote one) []) ∷ explicit (def (quote two) []) ∷ [])) ∷ [])))) λ where
      (def (quote two) []) → unify h (lit (nat 2))
      _ → typeError (strErr "wrong projection" ∷ [])
    where
    explicit = arg (arg-info visible (modality relevant quantity-ω))

selected : Nat
selected = project

selection : selected ≡ 2
selection = refl
