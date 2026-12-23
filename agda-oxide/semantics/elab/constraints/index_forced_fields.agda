{-# OPTIONS --safe --without-K #-}

module index_forced_fields where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The index of a cons cell determines the length and both elements.
data List₁ (A : Set) : Set where
  nil : List₁ A
  cons : A → List₁ A → List₁ A

data View {A : Set} : List₁ A → Set where
  empty : View nil
  cell : (x : A) (xs : List₁ A) → View (cons x xs)

head : ∀ {A} (d : A) → List₁ A → A
head d nil = d
head d (cons x _) = x

tail : ∀ {A} → List₁ A → List₁ A
tail nil = nil
tail (cons _ xs) = xs

-- Each field that occurs in the index is a function of the index, so it can
-- be read at run time even when the pattern binds it erased.
rebuild : ∀ {A} (d : A) (xs : List₁ A) → View xs → View xs
rebuild d nil empty = empty
rebuild d ys@(cons _ _) (cell _ _) = cell (head d ys) (tail ys)

determined : ∀ {A} (d : A) {xs} (v : View xs) → rebuild d xs v ≡ v
determined d empty = refl
determined d (cell x xs) = refl

-- A field below a function is not determined: two inputs give one index.
data Constant : ℕ → Set where
  constant : (n : ℕ) → Constant zero

not-injective : Constant zero
not-injective = constant (suc zero)
