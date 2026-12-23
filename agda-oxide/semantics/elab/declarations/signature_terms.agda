{-# OPTIONS --safe --without-K #-}

module signature_terms where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- [apply] is a left fold, so supplying arguments in two groups builds the
-- same application as supplying them together.
module Application (Term : Set) (app : Term → Term → Term) where

  _++_ : List Term → List Term → List Term
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  apply : Term → List Term → Term
  apply head [] = head
  apply head (x ∷ xs) = apply (app head x) xs

  apply-append : ∀ head xs ys →
    apply head (xs ++ ys) ≡ apply (apply head xs) ys
  apply-append head [] ys = refl
  apply-append head (x ∷ xs) ys = apply-append (app head x) xs ys
