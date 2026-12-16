{-# OPTIONS --safe --without-K #-}

module example_assets where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)

-- The generated module lists the examples in strictly increasing path
-- order. Paths are modelled by their positions in that order; such a list
-- names no example twice, so a copy writes each file once.
data ⊥ : Set where

data _<_ : Nat → Nat → Set where
  z<s : {n : Nat} → zero < suc n
  s<s : {m n : Nat} → m < n → suc m < suc n

<-trans : {a b c : Nat} → a < b → b < c → a < c
<-trans z<s (s<s q) = z<s
<-trans (s<s p) (s<s q) = s<s (<-trans p q)

<-irrefl : {a : Nat} → a < a → ⊥
<-irrefl (s<s p) = <-irrefl p

data Increasing : List Nat → Set where
  none : Increasing []
  one : (x : Nat) → Increasing (x ∷ [])
  more : {x y : Nat} {ys : List Nat} →
         x < y → Increasing (y ∷ ys) → Increasing (x ∷ y ∷ ys)

data _∈_ (x : Nat) : List Nat → Set where
  here : {xs : List Nat} → x ∈ (x ∷ xs)
  there : {y : Nat} {xs : List Nat} → x ∈ xs → x ∈ (y ∷ xs)

-- Every later path comes after the first.
later : {x y : Nat} {ys : List Nat} → Increasing (x ∷ ys) → y ∈ ys → x < y
later (more p rest) here = p
later (more p rest) (there q) = <-trans p (later rest q)

no-repeat : {x : Nat} {xs : List Nat} → Increasing (x ∷ xs) → x ∈ xs → ⊥
no-repeat sorted member = <-irrefl (later sorted member)
