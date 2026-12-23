{-# OPTIONS --safe --without-K #-}

module instances_records where

open import Agda.Builtin.Equality using (_≡_; refl)

-- A container pairs a type of shapes with the positions at each shape.
record Container : Set₁ where
  constructor container
  field
    shape : Set
    position : shape → Set

open Container using (shape; position)

transport : {A : Set₁} (P : A → Set₁) {x y : A} → x ≡ y → P x → P y
transport P refl value = value

Positions : Set → Set₁
Positions S = S → Set

-- The two fields determine the pair, which has eta.
determined : (c d : Container) (same : shape c ≡ shape d) →
             transport Positions same (position c) ≡ position d → c ≡ d
determined (container S P) (container .S .P) refl refl = refl

rebuilt : (c : Container) → container (shape c) (position c) ≡ c
rebuilt c = refl
