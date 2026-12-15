{-# OPTIONS --safe --without-K #-}

module eval_deferred where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- A completed demand stores the result for this call. Repeating a
-- demand preserves both the value and the populated cell.
module Demand (Source Value : Set) (evaluate : Source → Value) where
  record Cell : Set where
    constructor delayed
    field
      source : Source
      saved : Maybe Value

  value : Cell → Value
  value (delayed t nothing) = evaluate t
  value (delayed t (just v)) = v

  force : Cell → Cell
  force (delayed t saved) = delayed t (just (value (delayed t saved)))

  same-value : ∀ cell → value (force cell) ≡ value cell
  same-value (delayed t saved) = refl

  at-most-once : ∀ cell → force (force cell) ≡ force cell
  at-most-once (delayed t saved) = refl
