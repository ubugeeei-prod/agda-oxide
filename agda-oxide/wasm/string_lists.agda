{-# OPTIONS --safe --without-K #-}

module string_lists where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- [to_list] reads a string from its end and puts each character before the
-- list so far, which restores the order of the reversed characters.
module _ {A : Set} where
  _++_ : List A → List A → List A
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  infixr 5 _++_

  onto : List A → List A → List A
  onto [] list = list
  onto (x ∷ xs) list = onto xs (x ∷ list)

  onto-onto : ∀ xs done list → onto (onto xs done) list ≡ onto done (xs ++ list)
  onto-onto [] done list = refl
  onto-onto (x ∷ xs) done list = onto-onto xs (x ∷ done) list

  right-unit : ∀ xs → xs ++ [] ≡ xs
  right-unit [] = refl
  right-unit (x ∷ xs) rewrite right-unit xs = refl

  in-order : ∀ xs → onto (onto xs []) [] ≡ xs
  in-order xs rewrite onto-onto xs [] [] = right-unit xs
