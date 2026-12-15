{-# OPTIONS --safe --without-K #-}

module eval_bounds where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Terms name a variable by its distance from the innermost binder (an index);
-- values name it by its distance from the outermost (a level). With n
-- variables in scope the two are related by ⌊ n , x ⌋ = n ∸ suc x.

⌊_,_⌋ : (n x : ℕ) → ℕ
⌊ n , x ⌋ = n - suc x

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl

+-∸-cancelˡ : ∀ m n → (m + n) - m ≡ n
+-∸-cancelˡ zero n = refl
+-∸-cancelˡ (suc m) n = +-∸-cancelˡ m n

+-zero : ∀ m → m + 0 ≡ m
+-zero zero = refl
+-zero (suc m) rewrite +-zero m = refl

+-∸-cancelʳ : ∀ m n → (m + n) - n ≡ m
+-∸-cancelʳ m zero rewrite +-zero m = refl
+-∸-cancelʳ m (suc n) rewrite +-suc m n = +-∸-cancelʳ m n

infix 4 _≤_
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

sym : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
sym refl = refl
