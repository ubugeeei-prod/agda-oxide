{-# OPTIONS --safe --without-K #-}

-- Propositional equality and equational reasoning.
module prelude.equality where

open import Agda.Builtin.Equality public using (_≡_; refl)

sym : ∀ {a} {A : Set a} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {a} {A : Set a} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {a b} {A : Set a} {B : Set b} (f : A → B) {x y : A} →
  x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c}
  (f : A → B → C) {x y : A} {u v : B} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

subst : ∀ {a p} {A : Set a} (P : A → Set p) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

-- Chains of equalities, read from top to bottom:
--
--   begin a ≡⟨ p ⟩ b ≡⟨⟩ c ∎
module ≡-reasoning {a} {A : Set a} where

  infix  1 begin_
  infixr 2 _≡⟨_⟩_ _≡⟨⟩_
  infix  3 _∎

  begin_ : {x y : A} → x ≡ y → x ≡ y
  begin p = p

  _≡⟨_⟩_ : (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
  x ≡⟨ p ⟩ q = trans p q

  _≡⟨⟩_ : (x : A) {y : A} → x ≡ y → x ≡ y
  x ≡⟨⟩ p = p

  _∎ : (x : A) → x ≡ x
  x ∎ = refl
