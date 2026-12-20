{-# OPTIONS --safe --without-K #-}

module head_targets where

open import Agda.Builtin.Equality using (_≡_; refl)

-- The target fixes both endpoints of the map before its two
-- inverse laws determine the omitted argument.
module InverseLaws where
  open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

  Law : Set → Set
  Law A = {a b : A} → (u v : a ≡ b) → u ≡ v

  record Family : Set₁ where
    field
      Carrier : Set
      law : Law Carrier

  Pack : Set₁
  Pack = Σ Set Law

  record Iso (A B : Set₁) : Set₁ where
    constructor iso
    field
      to : A → B
      from : B → A
      section : ∀ x → to (from x) ≡ x
      retraction : ∀ x → from (to x) ≡ x

  make : {A B : Set₁} → (f : A → B) → (g : B → A) →
    (∀ x → f (g x) ≡ x) → (∀ x → g (f x) ≡ x) → Iso A B
  make = iso

  refl-at : {A : Set₁} → (x : A) → x ≡ x
  refl-at _ = refl

  view : Iso Family Pack
  view = make (λ u → Family.Carrier u , Family.law u) _ refl-at refl-at

  recovered : (v : Pack) → Family.Carrier (Iso.from view v) ≡ fst v
  recovered v = refl
