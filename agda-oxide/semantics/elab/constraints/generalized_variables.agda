{-# OPTIONS --safe --without-K #-}

module generalized_variables where

open import Agda.Builtin.Nat using (zero; suc; _+_; _<_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The two unnamed arguments of v precede v, which precedes n.
-- Specializing both arguments leaves only v to supply.
module Unnamed where
  data V (T : Set) (i : ℕ) : Set where
    wrap : T → V T i

  variable
    v : V _ _
    n : ℕ

  remember : v ≡ v → n ≡ n
  remember _ = refl

  ordered : (w : V ℕ 3) → remember {ℕ} {3} {w} {4} refl ≡ refl
  ordered w = refl

  Fixed : V ℕ 2 → Set
  Fixed w = w ≡ w

  specialized : Fixed v
  specialized = refl

  solved : (w : V ℕ 2) → specialized {w} ≡ refl
  solved w = refl

-- A nested section's parameter of the same spelling does not change an
-- earlier variable's type. The variable still takes a natural number
-- when the nested section's parameter is Bool.
module Declaring (X : Set) where
  variable
    u : X

  module Using (X : Set) where
    keep : X → u ≡ u
    keep x = refl

capture : Declaring.Using.keep ℕ Bool {u = 0} true ≡ refl
capture = refl
