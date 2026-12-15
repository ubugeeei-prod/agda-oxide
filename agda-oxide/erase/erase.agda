{-# OPTIONS --safe --without-K #-}

module erase where

open import erase_ir public
  using (Mask; keep; lookup; erased-at; position; Expr; arg; lit; add; ifz; eval; rename)
open import erase_classify public
  using (Retained; arg; lit; add; ifz; Same-length; nil; cons; cong; cong₂; lookup-kept; choose; choose-cong; eval-choose; erase-preserves)
open import erase_terms public
  using (split; if_then_else_; emitted-split; emitted-split-correct; successor; triangle; loop; loop-correct)
