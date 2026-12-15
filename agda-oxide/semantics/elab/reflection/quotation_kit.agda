{-# OPTIONS --safe --without-K #-}

module quotation_kit where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- The reflected argument builder uses a left-associated application.
-- Recovering the spine from the outside must restore the original order.
module Constructor (Field : Set) where
  data Term : Set where
    head : Term
    apply : Term → Field → Term

  build : Term → List Field → Term
  build t [] = t
  build t (x ∷ xs) = build (apply t x) xs

  fields : Term → List Field → List Field
  fields head xs = xs
  fields (apply t x) xs = fields t (x ∷ xs)

  recover : ∀ t xs → fields (build t xs) [] ≡ fields t xs
  recover t [] = refl
  recover t (x ∷ xs) = recover (apply t x) xs

  in-order : ∀ xs → fields (build head xs) [] ≡ xs
  in-order xs = recover head xs
