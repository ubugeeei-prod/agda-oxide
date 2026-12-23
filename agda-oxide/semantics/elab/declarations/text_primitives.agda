{-# OPTIONS --safe --without-K #-}

module text_primitives where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.List using (List; []; _∷_)

data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

-- [primStringUncons] agrees with the view of a string as its characters.
module Uncons (Char : Set) where

  uncons : List Char → Maybe (Char × List Char)
  uncons [] = nothing
  uncons (c ∷ cs) = just (c , cs)

  rebuild : Maybe (Char × List Char) → List Char
  rebuild nothing = []
  rebuild (just (c , cs)) = c ∷ cs

  uncons-loses-nothing : ∀ cs → rebuild (uncons cs) ≡ cs
  uncons-loses-nothing [] = refl
  uncons-loses-nothing (_ ∷ _) = refl
