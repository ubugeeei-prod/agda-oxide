{-# OPTIONS --safe --without-K #-}

module metas_creation where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

module InferredLargeDomains where
  open import Agda.Primitive using (Level; lsuc; Setω)

  record Carrier (l : Level) : Set (lsuc l) where
    field A : Set l

  record Witness (r : (l : Level) → Carrier l) : Set where

  at-level : ∀ {l r} → Witness r → Carrier l
  at-level {l} {r} _ = r l

  at-level-β : ∀ {l r} (w : Witness r) → at-level {l} w ≡ r l
  at-level-β w = refl

  record Packed : Setω where
    field contents : (l : Level) → Set l

  pack : ∀ t → Packed
  pack t = record { contents = t }

  pack-β : ∀ (t : (l : Level) → Set l) l → Packed.contents (pack t) l ≡ t l
  pack-β t l = refl

module IrrelevantEvidence where
  data Evidence : ℕ → Set where
    step : (n : ℕ) → Evidence (suc n)

  probe : (n : ℕ) → .(Evidence n) → ℕ
  probe zero _ = zero
  probe (suc n) _ = n

  inherit : (n : ℕ) (witness : Evidence n) → probe n _ ≡ probe n witness
  inherit n witness = refl

  insensitive : (n : ℕ) (left right : Evidence n) → probe n left ≡ probe n right
  insensitive n left right = refl

  reduction : probe 4 (step 3) ≡ 3
  reduction = refl
