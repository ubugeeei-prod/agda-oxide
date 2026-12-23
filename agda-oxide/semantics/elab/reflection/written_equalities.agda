{-# OPTIONS --safe --without-K #-}

module written_equalities where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import Agda.Builtin.Reflection
  using (Term; TC; bindTC; inferType; unify; typeError; def; arg; lit; nat)
open import Agda.Builtin.Unit using (⊤)

two : Nat
two = 2

-- Both endpoints compute to the same number.
proof : two ≡ 1 + 1
proof = refl

macro
  -- Answers 1 only if the left endpoint still has its name.
  left-name : Term → TC ⊤
  left-name hole = bindTC (inferType (def (quote proof) [])) λ where
    (def (quote _≡_) (_ ∷ _ ∷ arg _ (def (quote two) []) ∷ _ ∷ [])) →
      unify hole (lit (nat 1))
    _ → typeError []

kept : left-name ≡ 1
kept = refl
