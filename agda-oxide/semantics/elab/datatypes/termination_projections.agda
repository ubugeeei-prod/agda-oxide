{-# OPTIONS --safe --without-K #-}

module termination_projections where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (suc) renaming (Nat to ℕ)

-- A definition stands for a field when every copy between them passes its
-- receiver on unchanged.
data Forwards {R A : Set} (field-of : R → A) : (R → A) → Set where
  itself : Forwards field-of field-of
  copy : ∀ {f} (g : R → A) → (∀ r → g r ≡ f r) → Forwards field-of f →
    Forwards field-of g

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- Reading the field instead of the definition gives the same value.
same-value : ∀ {R A : Set} {field-of g : R → A} → Forwards field-of g →
  ∀ r → g r ≡ field-of r
same-value itself r = refl
same-value (copy g same rest) r = trans (same r) (same-value rest r)

-- Positions count from the first argument, and variables from the last. A
-- parameter at [position] of [arity] is the variable [arity - 1 - position].
data Position : (arity index position : ℕ) → Set where
  last : ∀ {n} → Position (suc n) 0 n
  earlier : ∀ {n index position} → Position n index position →
    Position (suc n) (suc index) position

unique : ∀ {n index p q} → Position n index p → Position n index q → p ≡ q
unique last last = refl
unique (earlier a) (earlier b) = unique a b
