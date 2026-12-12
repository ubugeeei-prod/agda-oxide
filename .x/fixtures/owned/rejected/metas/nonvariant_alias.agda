-- Pinned Agda 2.8.0 rejects this module with [UnsolvedMetaVariables].
{-# OPTIONS --safe --without-K #-}
module nonvariant_alias where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

Endo : Set → Set
Endo A = A → A

abbreviated : ℕ → Endo ℕ
abbreviated zero m = zero
abbreviated (suc n) m = n

data R : ℕ → Set where

H : ∀ n {m : ℕ} → R (abbreviated n m) → Set
H n p = ℕ

-- Comparing the two blocked calls cannot determine m from k.
test : ∀ n k → R (abbreviated n k) → Set
test n k p = H n p
