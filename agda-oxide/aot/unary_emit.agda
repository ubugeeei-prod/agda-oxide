{-# OPTIONS --safe --without-K #-}

module unary_emit where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- A unary object checks its incoming word before the first step. The
-- prefix failure bit survives masking the effects of an inactive body.
data Exit : Set where
  invalid exhausted : Exit
  value : Nat → Exit
  backedge : Nat → Exit

or and : Bool → Bool → Bool
or true _ = true
or false b = b
and false _ = false
and true b = b

finish : Bool → Bool → Nat → Nat → Exit
finish true _ _ _ = invalid
finish false false _ n = value n
finish false true zero _ = exhausted
finish false true (suc fuel) _ = backedge fuel

decide : Bool → Bool → Bool → Bool → Nat → Nat → Exit
decide prefix active failed repeat fuel n =
  finish (or prefix (and active failed)) (and active repeat) fuel n

guard-sticks : ∀ active failed repeat fuel n →
  decide true active failed repeat fuel n ≡ invalid
guard-sticks active failed repeat fuel n = refl

skip : ∀ failed repeat fuel n →
  decide false false failed repeat fuel n ≡ value n
skip failed repeat fuel n = refl

failure-before-fuel : ∀ repeat n →
  decide false true true repeat zero n ≡ invalid
failure-before-fuel repeat n = refl

last-repeat : ∀ n → decide false true false true zero n ≡ exhausted
last-repeat n = refl
