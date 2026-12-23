{-# OPTIONS --safe --without-K #-}

module declared_sorts where

open import Agda.Primitive using (Level; Set; lsuc; _⊔_)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Each type below has the sort that its own telescope declares, so that a
-- variable of the type has one level however it is generalized.

variable
  ℓ ℓ′ : Level

carrier : (A : Set ℓ) → Set ℓ
carrier A = A

predicate : (A : Set ℓ) (ℓ′ : Level) → Set (ℓ ⊔ lsuc ℓ′)
predicate A ℓ′ = A → Set ℓ′

dependent-family : (A : Set ℓ) (B : A → Set ℓ′) → Set (ℓ ⊔ ℓ′)
dependent-family A B = (x : A) → B x

reflexivity : (A : Set ℓ) (R : A → A → Set ℓ′) → Set (ℓ ⊔ ℓ′)
reflexivity A R = ∀ a → R a a

-- A variable's index counts binders from the inside. Below [depth] binders
-- it leads back to the slot that the telescope counts from the outside.
data Below : ℕ → Set where
  newest : ∀ {depth} → Below (suc depth)
  older : ∀ {depth} → Below depth → Below (suc depth)

index : ∀ {depth} → Below depth → ℕ
index newest = zero
index (older i) = suc (index i)

slot : ∀ {depth} → Below depth → ℕ
slot {suc depth} newest = depth
slot (older i) = slot i

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl

+-zero : ∀ n → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) rewrite +-zero n = refl

slot-of-index : ∀ {depth} (i : Below depth) → suc (slot i + index i) ≡ depth
slot-of-index {suc depth} newest rewrite +-zero depth = refl
slot-of-index (older i)
  rewrite +-suc (slot i) (index i) | slot-of-index i = refl

-- Which written forms are recognized is covered by the executable cases.
