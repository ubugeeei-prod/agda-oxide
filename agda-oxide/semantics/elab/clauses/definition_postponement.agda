{-# OPTIONS --safe --without-K #-}

module definition_postponement where

open import Agda.Builtin.Nat using (zero) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A local signature can learn its datatype parameter from the enclosing
-- clause. The helper's own constructor pattern does not determine it.
data Witness (A : Set) : Set where
  witness : A → Witness A

Claim : {A : Set} → Witness A → Set
Claim value = ℕ

use-local : Witness ℕ → ℕ
use-local value = helper value zero
  where
  helper : ∀ value (claim : Claim value) → ℕ
  helper (witness _) claim = claim

use-local-β : use-local (witness zero) ≡ zero
use-local-β = refl

use-named : Witness ℕ → ℕ
use-named value = helper value zero
  module Named where
    helper : ∀ value (claim : Claim value) → ℕ
    helper (witness _) claim = claim

use-named-β : Named.helper (witness zero) (witness zero) zero ≡ zero
use-named-β = refl
