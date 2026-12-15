{-# OPTIONS --safe --without-K #-}

module eval_quotation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

-- The quotation table may reuse only completed reads at the same
-- binder level. A miss, eviction, or collision can always recompute.
module Read (Value Syntax : Set) (readBack : ℕ → Value → Syntax) where
  data Entry (level : ℕ) (v : Value) : Set where
    miss : Entry level v
    hit : (term : Syntax) → term ≡ readBack level v → Entry level v

  read : ∀ {level v} → Entry level v → Syntax
  read {level} {v} miss = readBack level v
  read (hit term proof) = term

  sound : ∀ {level v} (entry : Entry level v) → read entry ≡ readBack level v
  sound miss = refl
  sound (hit term proof) = proof

  remember : ∀ {level v} → Entry level v → Entry level v
  remember entry = hit (read entry) (sound entry)

  reuse : ∀ {level v} (entry : Entry level v) → read (remember entry) ≡ read entry
  reuse entry = refl
