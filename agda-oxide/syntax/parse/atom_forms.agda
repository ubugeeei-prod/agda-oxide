{-# OPTIONS --safe --without-K #-}

module atom_forms where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Classify three consecutive dot tokens by the two gaps between them.
data Form : Set where
  dotted ellipsis : Form

dots : Bool → Bool → Form
dots true true = ellipsis
dots _ _ = dotted

data Adjacent : Bool → Bool → Set where
  joined : Adjacent true true

ellipsis-adjacent : ∀ left right → dots left right ≡ ellipsis →
  Adjacent left right
ellipsis-adjacent false right ()
ellipsis-adjacent true false ()
ellipsis-adjacent true true _ = joined

adjacent-ellipsis : ∀ {left right} → Adjacent left right →
  dots left right ≡ ellipsis
adjacent-ellipsis joined = refl
