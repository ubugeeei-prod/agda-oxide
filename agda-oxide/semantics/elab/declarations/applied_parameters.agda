{-# OPTIONS --safe --without-K #-}

module applied_parameters where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A module's own parameters are the smallest number that any of its
-- definitions still takes: a definition below it may take more.

data _≤_ : ℕ → ℕ → Set where
  zero≤ : ∀ {n} → zero ≤ n
  suc≤ : ∀ {m n} → m ≤ n → suc m ≤ suc n

reflexive : ∀ n → n ≤ n
reflexive zero = zero≤
reflexive (suc n) = suc≤ (reflexive n)

transitive : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
transitive zero≤ q = zero≤
transitive (suc≤ p) (suc≤ q) = suc≤ (transitive p q)

fewer : ℕ → ℕ → ℕ
fewer zero n = zero
fewer (suc m) zero = zero
fewer (suc m) (suc n) = suc (fewer m n)

fewer-first : ∀ m n → fewer m n ≤ m
fewer-first zero n = zero≤
fewer-first (suc m) zero = zero≤
fewer-first (suc m) (suc n) = suc≤ (fewer-first m n)

fewer-second : ∀ m n → fewer m n ≤ n
fewer-second zero n = zero≤
fewer-second (suc m) zero = zero≤
fewer-second (suc m) (suc n) = suc≤ (fewer-second m n)

parameters : ℕ → List ℕ → ℕ
parameters found [] = found
parameters found (count ∷ rest) = parameters (fewer found count) rest

data _∈_ (n : ℕ) : List ℕ → Set where
  here : ∀ {ns} → n ∈ (n ∷ ns)
  there : ∀ {m ns} → n ∈ ns → n ∈ (m ∷ ns)

below-found : ∀ found counts → parameters found counts ≤ found
below-found found [] = reflexive found
below-found found (count ∷ rest) =
  transitive (below-found (fewer found count) rest) (fewer-first found count)

-- No definition takes fewer parameters than the module.
least : ∀ found {count counts} → count ∈ counts →
  parameters found counts ≤ count
least found {count} {_ ∷ rest} here =
  transitive (below-found (fewer found count) rest) (fewer-second found count)
least found {_} {other ∷ rest} (there member) = least (fewer found other) member

-- Record receivers and foreign sections are covered by the executable cases.
