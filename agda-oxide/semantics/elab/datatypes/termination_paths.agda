{-# OPTIONS --safe --without-K #-}

module termination_paths where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- Agda's order on arguments of paths: a point on a path that a constructor
-- pattern bound is below the pattern.
data Value : Set where
  var : ℕ → Value
  at-interval : Value → Value
  higher : Value → Value → Value → Value

data _<_ : Value → Value → Set where
  left-end : ∀ {l r p} → l < higher l r p
  right-end : ∀ {l r p} → r < higher l r p
  path : ∀ {l r p} → p < higher l r p
  -- Applying a path to an interval adds no descent of its own.
  point : ∀ {v w} → v < w → at-interval v < w

point-on-field : ∀ l r p → at-interval p < higher l r p
point-on-field l r p = point path

-- Every value has a rank that the order decreases, so no cycle of calls can
-- descend for ever.
_⊔_ : ℕ → ℕ → ℕ
zero ⊔ n = n
suc m ⊔ zero = suc m
suc m ⊔ suc n = suc (m ⊔ n)

rank : Value → ℕ
rank (var _) = zero
rank (at-interval v) = rank v
rank (higher l r p) = suc (rank l ⊔ (rank r ⊔ rank p))

data _≤_ : ℕ → ℕ → Set where
  z≤ : ∀ {n} → zero ≤ n
  s≤ : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤
≤-refl (suc n) = s≤ (≤-refl n)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤ _ = z≤
≤-trans (s≤ p) (s≤ q) = s≤ (≤-trans p q)

≤-left : ∀ m n → m ≤ (m ⊔ n)
≤-left zero n = z≤
≤-left (suc m) zero = ≤-refl (suc m)
≤-left (suc m) (suc n) = s≤ (≤-left m n)

≤-right : ∀ m n → n ≤ (m ⊔ n)
≤-right zero n = ≤-refl n
≤-right (suc m) zero = z≤
≤-right (suc m) (suc n) = s≤ (≤-right m n)

rank-decreases : ∀ {v w} → v < w → suc (rank v) ≤ rank w
rank-decreases (left-end {l} {r} {p}) = s≤ (≤-left (rank l) _)
rank-decreases (right-end {l} {r} {p}) =
  s≤ (≤-trans (≤-left (rank r) (rank p)) (≤-right (rank l) _))
rank-decreases (path {l} {r} {p}) =
  s≤ (≤-trans (≤-right (rank r) (rank p)) (≤-right (rank l) _))
rank-decreases (point below) = rank-decreases below
