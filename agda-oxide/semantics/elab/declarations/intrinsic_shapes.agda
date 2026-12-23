{-# OPTIONS --safe --without-K #-}

module intrinsic_shapes where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

data Role : Set where
  absent present : Role

-- The constructor without fields is the empty one, whatever the order of
-- declaration.
role : Nat → Role
role zero = absent
role (suc _) = present

data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

arrange : ∀ {A : Set} → Nat → A → A → A × A
arrange first-fields first second with role first-fields
... | absent = first , second
... | present = second , first

order-irrelevant : ∀ {A : Set} fields (empty full : A) →
  arrange zero empty full ≡ arrange (suc fields) full empty
order-irrelevant fields empty full = refl
