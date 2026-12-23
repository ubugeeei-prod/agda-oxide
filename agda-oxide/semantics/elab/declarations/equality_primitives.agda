{-# OPTIONS --safe --without-K #-}

module equality_primitives where

open import Agda.Builtin.Equality using (_≡_; refl)

-- Strict application has the value of ordinary application.
force : {A : Set} {B : A → Set} (x : A) → ((y : A) → B y) → B x
force x f = f x

force-lemma : {A : Set} {B : A → Set} (x : A) (f : (y : A) → B y) →
  force x f ≡ f x
force-lemma x f = refl
