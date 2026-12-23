{-# OPTIONS --safe --without-K #-}

module declaration_lambdas where

open import Agda.Builtin.Nat using (_+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

module GeneralizedClause where
  open import Agda.Builtin.Sigma using (Σ; _,_)
  variable
    P : Bool → Set

  data Holds (F : Σ Bool (λ _ → Bool) → Set) : Set where
    intro : F (true , false) → Holds F

  test : P true → Holds (λ { (x , y) → P x })
  test p = intro p

  computed : (F : Bool → Set) (p : F true) → test {P = F} p ≡ intro p
  computed F p = refl

module LambdaOperands where
  module Boxes where
    data Box : Set where
      ⌞_⌟ : ℕ → Box

  keep-first : ℕ → {extra : ℕ} → Boxes.Box → Boxes.Box → ℕ
  keep-first = λ where p {extra = n} Boxes.⌞ m ⌟ Boxes.⌞ k ⌟ → p + n + m

  separate : ∀ p n m k →
    keep-first p {extra = n} (Boxes.⌞ m ⌟) (Boxes.⌞ k ⌟) ≡ p + n + m
  separate p n m k = refl

  unbox : Boxes.Box → ℕ
  unbox = λ { Boxes.⌞ n ⌟ → n }

  unboxed : ∀ n → unbox (Boxes.⌞ n ⌟) ≡ n
  unboxed n = refl

module ConstructorChoice where
  data Left : Set where
    wrap : Bool → Left
  data Right : Set where
    wrap : Bool → Right
  data Result : Set where
    step : Bool → Left → Result
  data Other : Set where
    step : Bool → Right → Other

  apply : {A : Set} {P : A → Set} → ((x : A) → P x) → (x : A) → P x
  apply f x = f x

  case : {A B : Set} → A → (A → B) → B
  case x f = f x

  choose : Bool → Result
  choose x = apply (step x) (case x λ where
    true  → wrap true
    false → wrap false)

  preserves-input : ∀ x → choose x ≡ Result.step x (Left.wrap x)
  preserves-input true  = refl
  preserves-input false = refl
