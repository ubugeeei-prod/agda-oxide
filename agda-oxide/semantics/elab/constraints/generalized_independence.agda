{-# OPTIONS --safe --without-K #-}

module generalized_independence where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)

module IndependentFamily where
  variable
    ℓ : Level
    A B : Set ℓ
    P : A → Set ℓ
    x y : A
    f : (x : A) → P x
    xy : x ≡ y

  cong : ∀ {a b} {A : Set a} {B : Set b} {x y : A}
         (f : A → B) → x ≡ y → f x ≡ f y
  cong f refl = refl
  under-binder : (u : A) → cong f xy ≡ cong f xy
  under-binder u = refl
