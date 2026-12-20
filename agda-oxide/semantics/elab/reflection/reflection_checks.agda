{-# OPTIONS --safe --without-K #-}

module reflection_checks where

open import Agda.Builtin.Reflection
  using (Term; TC; bindTC; checkType; withNormalisation; def; con; arg;
         lit; nat; unify; typeError)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

record Bundle : Set where
  constructor pack
  field element : Nat

sample : Bundle
sample = pack 7

macro
  inspect : Term → TC ⊤
  inspect h = bindTC (checkType (def (quote sample) []) (quoteTerm Bundle)) λ where
    (def (quote sample) []) →
      bindTC (withNormalisation true
        (checkType (def (quote sample) []) (quoteTerm Bundle))) λ where
        (con (quote pack) (arg _ (lit (nat n)) ∷ [])) → unify h (lit (nat n))
        _ → typeError []
    _ → typeError []

answer : Nat
answer = inspect

law : answer ≡ 7
law = refl
