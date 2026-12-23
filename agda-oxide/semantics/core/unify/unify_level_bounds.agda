{-# OPTIONS --safe --without-K #-}

module unify_level_bounds where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- Levels with their maximum.
_⊔_ : Nat → Nat → Nat
zero ⊔ m = m
suc n ⊔ zero = suc n
suc n ⊔ suc m = suc (n ⊔ m)

infixl 6 _⊔_

data Empty : Set where

-- One equation [a = a ⊔ b] bounds [b] and does not choose it.
Bounds : Nat → Nat → Set
Bounds a b = a ≡ a ⊔ b

open-choice : Σ Nat λ a → Σ Nat λ b → Σ (Bounds a b) λ _ → a ≡ b → Empty
open-choice = 1 , 0 , refl , λ ()

-- The reciprocal equation over the same maximum makes the two equal.
reciprocal : ∀ {a b} → a ≡ a ⊔ b → b ≡ a ⊔ b → a ≡ b
reciprocal {a} {b} p q = join p q
  where
  join : {x y z : Nat} → x ≡ z → y ≡ z → x ≡ y
  join refl refl = refl

-- The same holds for a maximum of three, whatever the remaining bound is.
triple : ∀ {a b c} → a ≡ a ⊔ b ⊔ c → b ≡ a ⊔ b ⊔ c → a ≡ b
triple {a} {b} {c} p q = join p q
  where
  join : {x y z : Nat} → x ≡ z → y ≡ z → x ≡ y
  join refl refl = refl

-- Two bounds that share only a middle level need not be equal.
middle : Σ Nat λ a → Σ Nat λ b → Σ Nat λ c →
         Σ (Bounds a c) λ _ → Σ (Bounds b a) λ _ → a ≡ b → Empty
middle = 0 , 1 , 0 , refl , refl , λ ()
