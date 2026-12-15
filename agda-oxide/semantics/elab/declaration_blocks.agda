{-# OPTIONS --safe --without-K #-}

module declaration_blocks where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

module InstanceScope where
  read : ⦃ ℕ ⦄ → ℕ
  read ⦃ n ⦄ = n

  data Wrap : Set where
    wrap : ℕ → Wrap

  readWrap : ⦃ Wrap ⦄ → Wrap
  readWrap ⦃ w ⦄ = w

  positive : ℕ → Bool
  positive zero = false
  positive (suc _) = true

  instance
    module _ where
      plain : ℕ
      plain = zero
    first = suc plain
    module _ ⦃ n : ℕ ⦄ where instance
      second : Wrap
      second = wrap n
    value = positive read

  chooses-inner : readWrap ≡ wrap (suc zero)
  chooses-inner = refl

  chooses-earlier : value ≡ true
  chooses-earlier = refl
