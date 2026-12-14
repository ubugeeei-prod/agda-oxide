{-# OPTIONS --safe --without-K #-}

module runtime_jit where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Semantics of the closed residual program. Host instruction encodings and
-- executable memory lifetime are checked at the native implementation boundary.
data Scalar : Set where
  boolean : Bool → Scalar
  natural : Nat → Scalar

encode : Scalar → Nat
encode (boolean false) = zero
encode (boolean true) = suc zero
encode (natural n) = n

select : Bool → Scalar → Scalar → Scalar
select false yes no = no
select true yes no = yes

select-word : Bool → Nat → Nat → Nat
select-word false yes no = no
select-word true yes no = yes

selection-preserves-result : (b : Bool) (yes no : Scalar) →
  encode (select b yes no) ≡ select-word b (encode yes) (encode no)
selection-preserves-result false yes no = refl
selection-preserves-result true yes no = refl

-- A known index selects a typed leaf. At an unknown index the dispatcher
-- preserves the result type of the checked family at each input.
data Plan (F : Bool → Set) : Set where
  split : F false → F true → Plan F

interpret : ∀ {F} → Plan F → (b : Bool) → F b
interpret (split no yes) false = no
interpret (split no yes) true = yes

tabulate : ∀ {F : Bool → Set} → ((b : Bool) → F b) → Plan F
tabulate f = split (f false) (f true)

specialization : ∀ {F : Bool → Set} (f : (b : Bool) → F b) b → interpret {F} (tabulate {F} f) b ≡ f b
specialization f false = refl
specialization f true = refl
