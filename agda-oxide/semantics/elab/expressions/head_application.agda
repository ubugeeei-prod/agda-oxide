{-# OPTIONS --safe --without-K #-}

module head_application where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

module DependentOperand where
  data Choice (A B : Set) : Set where
    left : A → Choice A B
    right : B → Choice A B

  choose : ∀ {A B : Set} {C : Choice A B → Set} →
           ((x : A) → C (left x)) → ((y : B) → C (right y)) →
           ((decision : Choice A B) → C decision)
  choose f _ (left x) = f x
  choose _ g (right y) = g y

  data Tagged (n : ℕ) : Set where
    tag : Tagged n

  Poly : Set
  Poly = {n : ℕ} → Tagged n → ℕ

  apply-choice : Choice Poly Poly → ℕ
  apply-choice decision = choose (λ f → f (tag {3})) (λ f → f (tag {4})) decision

  finds-domain : apply-choice (right (λ {n} _ → n)) ≡ 4
  finds-domain = refl

  _∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
  (f ∘ g) x = f (g x)

  -- The result of choose supplies both section domains. The missing
  -- functions take a hidden natural before the explicit tag.
  inject : Choice Poly Poly → {n : ℕ} → Tagged n → Choice ℕ ℕ
  inject = choose (left ∘_) (right ∘_)

  left-law : inject (left (λ {n} _ → n)) (tag {3}) ≡ left 3
  left-law = refl

  right-law : inject (right (λ {n} _ → n)) (tag {4}) ≡ right 4
  right-law = refl

module ConstantResult where
  apply : {A : Set} {B : A → Set} → ((x : A) → B x) → (x : A) → B x
  apply f x = f x

  -- A constant family permits comparison at any index. The value still
  -- comes from applying the function to the written operand.
  constant : ∀ {A : Set} → Set → A → Set
  constant T _ = T

  same-result : ∀ {A T : Set} (x y : A) → constant T x ≡ constant T y
  same-result x y = refl

  uses-written-operand : ∀ {A T : Set} (f : A → T) (x : A)
                       → apply {B = constant T} f x ≡ f x
  uses-written-operand f x = refl
