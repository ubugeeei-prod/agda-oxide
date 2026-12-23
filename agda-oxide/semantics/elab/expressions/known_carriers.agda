{-# OPTIONS --safe --without-K #-}

module known_carriers where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- A head takes hidden arguments before its written ones. When the expected
-- type shows the hidden ones, the head takes them first.
module _ {Head Argument : Set} (apply : Head → Argument → Head) where
  apply-all : Head → List Argument → Head
  apply-all head [] = head
  apply-all head (a ∷ as) = apply-all (apply head a) as

  _++_ : List Argument → List Argument → List Argument
  [] ++ bs = bs
  (a ∷ as) ++ bs = a ∷ (as ++ bs)

  -- The result is the application to all of the arguments.
  hidden-first : ∀ hidden written head →
    apply-all (apply-all head hidden) written ≡
    apply-all head (hidden ++ written)
  hidden-first [] written head = refl
  hidden-first (a ∷ hidden) written head =
    hidden-first hidden written (apply head a)
