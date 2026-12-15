{-# OPTIONS --safe --without-K #-}

module unify_sorts where

open import Agda.Builtin.Bool using (Bool; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Model equality of finite fibrant and strict universes.
-- The level relation is supplied by the separate level judgment.
data Sort (Level : Set) : Set where
  fibrant strict : Level → Sort Level

compare : ∀ {Level : Set} → (Level → Level → Bool) →
          Sort Level → Sort Level → Bool
compare levels (fibrant l) (fibrant r) = levels l r
compare _ (fibrant _) (strict _) = false
compare _ (strict _) (fibrant _) = false
compare levels (strict l) (strict r) = levels l r

strict-fibrant-mismatch : ∀ {Level : Set}
                          (levels : Level → Level → Bool) (l r : Level) →
                          compare levels (strict l) (fibrant r) ≡ false
strict-fibrant-mismatch _ _ _ = refl

fibrant-strict-mismatch : ∀ {Level : Set}
                          (levels : Level → Level → Bool) (l r : Level) →
                          compare levels (fibrant l) (strict r) ≡ false
fibrant-strict-mismatch _ _ _ = refl

strict-levels : ∀ {Level : Set} (levels : Level → Level → Bool)
                (l r : Level) → compare levels (strict l) (strict r) ≡ levels l r
strict-levels _ _ _ = refl
