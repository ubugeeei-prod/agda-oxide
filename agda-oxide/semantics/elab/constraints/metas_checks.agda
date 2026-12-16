{-# OPTIONS --safe --without-K #-}

module metas_checks where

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

-- An obligation covers a hole only if forcing its solution exposes that
-- hole. In the fragment below each application supplies one argument
-- and each lambda or clause binder consumes one. At a constructor, or
-- at a binder with no argument left, the index can ignore the tail.
module Coverage where
  data Head : Set where
    rigid : Head
    hole : ℕ → Head

  data Code : Set where
    unknown : Head → Code
    construct : Code
    supply : Code → Code
    bind : Code → Code

  expose : Code → ℕ → Head
  expose (unknown h) n = h
  expose construct n = rigid
  expose (supply c) n = expose c (suc n)
  expose (bind c) zero = rigid
  expose (bind c) (suc n) = expose c n

  data Skip : Code → ℕ → Set where
    made : ∀ {n} → Skip construct n
    waiting : ∀ {c} → Skip (bind c) zero
    pushed : ∀ {c n} → Skip c (suc n) → Skip (supply c) n
    consumed : ∀ {c n} → Skip c n → Skip (bind c) (suc n)

  no-hole : ∀ {c n} → Skip c n → expose c n ≡ rigid
  no-hole made = refl
  no-hole waiting = refl
  no-hole (pushed p) = no-hole p
  no-hole (consumed p) = no-hole p
