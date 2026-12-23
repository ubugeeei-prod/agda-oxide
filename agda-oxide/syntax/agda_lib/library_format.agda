{-# OPTIONS --safe --without-K #-}

module library_format where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

module _ (Field Text : Set) where

  data Line : Set where
    header : Field → Line
    content : Text → Line

  record Entry : Set where
    constructor entry
    field
      name : Field
      lines : List Text

  _++_ : {A : Set} → List A → List A → List A
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  -- The content lines before the first header, and the entries after them.
  record Groups : Set where
    constructor groups
    field
      before : List Text
      entries : List Entry

  collect : List Line → Groups
  collect [] = groups [] []
  collect (content text ∷ rest) with collect rest
  ... | groups before entries = groups (text ∷ before) entries
  collect (header name ∷ rest) with collect rest
  ... | groups before entries = groups [] (entry name before ∷ entries)

  -- Content without a field is an error.
  group : List Line → Maybe (List Entry)
  group lines with collect lines
  ... | groups [] entries = just entries
  ... | groups (_ ∷ _) _ = nothing

  contents : List Text → List Line
  contents [] = []
  contents (text ∷ rest) = content text ∷ contents rest

  written : List Entry → List Line
  written [] = []
  written (entry name lines ∷ rest) = header name ∷ (contents lines ++ written rest)

  all : Groups → List Line
  all (groups before entries) = contents before ++ written entries

  -- No line is lost or moved to another field.
  preserved : ∀ lines → all (collect lines) ≡ lines
  preserved [] = refl
  preserved (content text ∷ rest) with collect rest | preserved rest
  ... | groups _ _ | refl = refl
  preserved (header name ∷ rest) with collect rest | preserved rest
  ... | groups _ _ | refl = refl

  sound : ∀ lines {entries} → group lines ≡ just entries → written entries ≡ lines
  sound lines accepted with collect lines | preserved lines
  sound lines refl | groups [] entries | same = same
