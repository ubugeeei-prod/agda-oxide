{-# OPTIONS --safe --without-K #-}

module point_endpoints where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- A point returning a function needs its trailing argument before
-- its equation and the equation at the unit can both reduce.
data Point : Set where
  unit : Point
  atom : Nat → Point
  pair : Point → Point → Point

plus : Nat → Nat → Nat
plus m zero = m
plus m (suc n) = suc (plus m n)

image : Point → Nat → Nat
image unit _ = zero
image (atom m) n = plus m n
image (pair a b) n = plus (image a n) (image b n)

resume : (Point → Nat → Nat) → Point → Nat → Nat
resume f (pair a unit) n = plus (f a n) (f unit n)
resume f p n = f p n

sound : (p : Point) (n : Nat) → resume image p n ≡ image p n
sound unit n = refl
sound (atom m) n = refl
sound (pair a unit) n = refl
sound (pair a (atom m)) n = refl
sound (pair a (pair b c)) n = refl

right : (a : Point) → image (pair a unit) ≡ image a
right a = refl

-- An inverse appears underneath composition when a cancellation
-- endpoint is checked. No law about either operation is assumed.
module Composition (A : Set) (combine : A → A → A) (inverse : A → A) where
  data Expression : Set where
    value : A → Expression
    invert : Expression → Expression

  interpret : Expression → A
  interpret (value x) = x
  interpret (invert e) = inverse (interpret e)

  under-composition : (x y : Expression) →
    combine (interpret x) (interpret (invert y)) ≡
    combine (interpret x) (inverse (interpret y))
  under-composition x y = refl
