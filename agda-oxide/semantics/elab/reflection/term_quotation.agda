{-# OPTIONS --safe --without-K #-}

module term_quotation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

module _ {Term : Set} where

  data Shown : Set where
    unknown : Shown
    term : Term → Shown

  -- [spine ~left_out]: the first arguments are shown as unknown.
  spine : ℕ → List Term → List Shown
  spine left-out [] = []
  spine zero (x ∷ xs) = term x ∷ spine zero xs
  spine (suc left-out) (x ∷ xs) = unknown ∷ spine left-out xs

  drop : {A : Set} → ℕ → List A → List A
  drop zero xs = xs
  drop (suc n) [] = []
  drop (suc n) (x ∷ xs) = drop n xs

  length : {A : Set} → List A → ℕ
  length [] = zero
  length (_ ∷ xs) = suc (length xs)

  -- Leaving a parameter out keeps the position of what follows it.
  spine-length : ∀ left-out xs → length (spine left-out xs) ≡ length xs
  spine-length left-out [] = refl
  spine-length zero (x ∷ xs) rewrite spine-length zero xs = refl
  spine-length (suc left-out) (x ∷ xs) rewrite spine-length left-out xs = refl

  -- Past the parameters the arguments are as written.
  after-parameters : ∀ left-out xs →
    drop left-out (spine left-out xs) ≡ spine zero (drop left-out xs)
  after-parameters zero xs = refl
  after-parameters (suc left-out) [] = refl
  after-parameters (suc left-out) (x ∷ xs) = after-parameters left-out xs
