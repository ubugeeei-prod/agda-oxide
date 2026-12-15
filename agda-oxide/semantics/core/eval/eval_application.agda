{-# OPTIONS --safe --without-K #-}

module eval_application where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- Applying the remaining spine to the result of a consumed prefix
-- agrees with applying the full spine in source order. The binary
-- operation need not be associative.
module Spine (Value : Set) (apply : Value → Value → Value) where
  run : Value → List Value → Value
  run f [] = f
  run f (x ∷ xs) = run (apply f x) xs

  append : List Value → List Value → List Value
  append [] ys = ys
  append (x ∷ xs) ys = x ∷ append xs ys

  resume : ∀ f xs ys → run (run f xs) ys ≡ run f (append xs ys)
  resume f [] ys = refl
  resume f (x ∷ xs) ys = resume (apply f x) xs ys
