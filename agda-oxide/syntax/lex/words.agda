{-# OPTIONS --safe --without-K #-}

module words where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- What stands between the underscores of a word. A reserved part is a
-- keyword or a numeral.
data Part : Set where
  absent text reserved : Part

-- The parts after the first one. Only the last can be absent.
later-valid : Part → List Part → Bool
later-valid reserved rest = false
later-valid absent [] = true
later-valid absent (_ ∷ _) = false
later-valid text [] = true
later-valid text (part ∷ rest) = later-valid part rest

-- A word without underscores was already found not to be reserved.
valid : Part → List Part → Bool
valid first [] = true
valid reserved (_ ∷ _) = false
valid absent (part ∷ rest) = later-valid part rest
valid text (part ∷ rest) = later-valid part rest

data Free : Part → Set where
  absent : Free absent
  text : Free text

data AllFree : List Part → Set where
  [] : AllFree []
  _∷_ : ∀ {part parts} → Free part → AllFree parts → AllFree (part ∷ parts)

later-free : ∀ part rest → later-valid part rest ≡ true → AllFree (part ∷ rest)
later-free reserved rest ()
later-free absent [] valid′ = absent ∷ []
later-free absent (_ ∷ _) ()
later-free text [] valid′ = text ∷ []
later-free text (part ∷ rest) valid′ = text ∷ later-free part rest valid′

-- No part of a mixfix name is a keyword or a numeral.
name-free : ∀ first part rest →
  valid first (part ∷ rest) ≡ true → AllFree (first ∷ part ∷ rest)
name-free reserved part rest ()
name-free absent part rest valid′ = absent ∷ later-free part rest valid′
name-free text part rest valid′ = text ∷ later-free part rest valid′

-- Two underscores never stand side by side.
no-gap : ∀ part rest → later-valid absent (part ∷ rest) ≡ false
no-gap part rest = refl

-- _+_, foo__bar, and f_12
_ : valid absent (text ∷ absent ∷ []) ≡ true
_ = refl

_ : valid text (absent ∷ text ∷ []) ≡ false
_ = refl

_ : valid text (reserved ∷ []) ≡ false
_ = refl
