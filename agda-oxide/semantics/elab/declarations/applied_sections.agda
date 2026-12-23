{-# OPTIONS --safe --without-K #-}

module applied_sections where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- Sections are listed innermost first. A nested section keeps the part of
-- its path below the applied module and exchanges the part from there on.
module Paths (Section : Set) where

  _++_ : List Section → List Section → List Section
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  data Below (source : List Section) : List Section → Set where
    here : Below source source
    there : ∀ {section path} → Below source path → Below source (section ∷ path)

  local : ∀ {source path} → Below source path → List Section
  local here = []
  local (there {section} below) = section ∷ local below

  cong-∷ : ∀ x {xs ys : List Section} → xs ≡ ys → (x ∷ xs) ≡ (x ∷ ys)
  cong-∷ x refl = refl

  local-restores-path : ∀ {source path} (below : Below source path) →
    local below ++ source ≡ path
  local-restores-path here = refl
  local-restores-path (there {section} below) =
    cong-∷ section (local-restores-path below)

  copied-path : ∀ {source path} → Below source path → List Section →
    List Section
  copied-path below copy = local below ++ copy
