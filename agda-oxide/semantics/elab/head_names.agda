{-# OPTIONS --safe --without-K #-}

module head_names where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

module QuotedShadow where
  open import Agda.Builtin.Reflection using (Name)

  value = 1

  -- The new variable only hides the definition after the right-hand side.
  earlier : Name
  earlier = let value = quote value in value

  resolves : earlier ≡ quote value
  resolves = refl
