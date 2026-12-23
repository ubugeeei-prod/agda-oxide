{-# OPTIONS --safe --without-K #-}

module erase_folds where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

module _ {A B : Set} (step : A → B → B) where
  _++_ : List A → List A → List A
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  infixr 5 _++_

  -- A definition that splits its list once and passes the rest to itself.
  fold : List A → B → B
  fold [] state = state
  fold (x ∷ xs) state = fold xs (step x state)

  -- Its state after any prefix is all that the rest of the run needs, so a
  -- loop over a string can keep an index in place of the list.
  resumes : ∀ read rest state →
    fold (read ++ rest) state ≡ fold rest (fold read state)
  resumes [] rest state = refl
  resumes (x ∷ read) rest state = resumes read rest (step x state)
