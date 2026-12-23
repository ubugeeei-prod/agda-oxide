{-# OPTIONS --safe --without-K #-}

module head_plan where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- The planner records the latest operand first. `build` applies such a list
-- directly. `prepare` turns it into a chain in source order, and `finish`
-- applies that chain. Both give the same application.
module SourceOrder {Term Operand : Set} (apply : Term → Operand → Term) where

  build : Term → List Operand → Term
  build term [] = term
  build term (last ∷ earlier) = apply (build term earlier) last

  prepare : List Operand → List Operand → List Operand
  prepare [] prepared = prepared
  prepare (last ∷ earlier) prepared = prepare earlier (last ∷ prepared)

  finish : Term → List Operand → Term
  finish term [] = term
  finish term (first ∷ later) = finish (apply term first) later

  finish-prepared : ∀ term operands later →
    finish term (prepare operands later) ≡ finish (build term operands) later
  finish-prepared term [] later = refl
  finish-prepared term (last ∷ earlier) later =
    finish-prepared term earlier (last ∷ later)

  same-application : ∀ term operands →
    finish term (prepare operands []) ≡ build term operands
  same-application term operands = finish-prepared term operands []
