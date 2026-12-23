{-# OPTIONS --safe --without-K #-}

module sizes_comparison where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

-- Successors that both sides share do not matter to a comparison.
add : ∀ k {m n} → m ≤ n → (k + m) ≤ (k + n)
add zero m≤n = m≤n
add (suc k) m≤n = s≤s (add k m≤n)

remove : ∀ k {m n} → (k + m) ≤ (k + n) → m ≤ n
remove zero m≤n = m≤n
remove (suc k) (s≤s m≤n) = remove k m≤n

trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
trans z≤n _ = z≤n
trans (s≤s l≤m) (s≤s m≤n) = s≤s (trans l≤m m≤n)

suc-+ : ∀ m n → suc (m + n) ≡ (m + suc n)
suc-+ zero n = refl
suc-+ (suc m) n rewrite suc-+ m n = refl

-- A variable i below the bound u satisfies i + 1 + n ≤ v once u + n ≤ v.
below-bound : ∀ n {i u v} → suc i ≤ u → (n + u) ≤ v → (suc n + i) ≤ v
below-bound n {i} i<u u≤v rewrite suc-+ n i = trans (add n i<u) u≤v
