{-# OPTIONS --safe --without-K #-}

module definition_inline where

open import Agda.Primitive using (Level; Setω)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
record Package : Setω where
  no-eta-equality
  constructor pack
  field
    {level} : Level
    Carrier : Set level
    run : {A : Set} → Carrier → A → A
{-# INLINE pack #-}
identity : {A : Set} → Nat → A → A
identity n x = x
value : Package
value = pack Nat identity
example : Package.run value zero (suc zero) ≡ suc zero
example = refl
