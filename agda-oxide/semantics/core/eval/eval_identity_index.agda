{-# OPTIONS --safe --without-K #-}

module eval_identity_index where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

----------------------------------------------------------------------
-- The loop that a stuck composition of identity proofs stands for.
--
-- The evaluator builds the index of a composite from `Correct`, `Slide`
-- and `Combine` steps. Assume what each step means for loops up to
-- homotopy: the first two keep the loop, the third composes. Proves that
-- the extra steps, one pair for each composition already present in the
-- left proof, do not change the loop.

module Composite
  {Loop : Set}
  (_∙_ : Loop → Loop → Loop)
  (correct slide : Loop → Loop)
  (combine : Loop → Loop → Loop)
  (correct-same : ∀ p → correct p ≡ p)
  (slide-same : ∀ p → slide p ≡ p)
  (combine-composes : ∀ p q → combine p q ≡ p ∙ q)
  where

  shift : Loop → Loop
  shift p = correct (slide p)

  repeat : ℕ → Loop → Loop
  repeat zero p = p
  repeat (suc n) p = repeat n (shift p)

  repeat-same : ∀ n p → repeat n p ≡ p
  repeat-same zero p = refl
  repeat-same (suc n) p
    rewrite repeat-same n (shift p) | correct-same (slide p) = slide-same p

  composite : ℕ → Loop → Loop → Loop
  composite m left right =
    repeat (suc m) (combine left (slide (repeat m right)))

  composes : ∀ m left right → composite m left right ≡ left ∙ right
  composes m left right
    rewrite repeat-same (suc m) (combine left (slide (repeat m right)))
          | slide-same (repeat m right)
          | repeat-same m right = combine-composes left right
