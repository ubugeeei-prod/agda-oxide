{-# OPTIONS --safe --without-K #-}

module instances_levels where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A candidate for a function carrier must fit both component levels.
-- This model assumes that the sorts of the arguments have been read
-- correctly. It does not model elaboration or unification.
module CarrierLevels {L : Set} (_⊔_ : L → L → L) where
  record Fits (a b x y : L) : Set where
    constructor fits
    field
      domain : a ≡ x
      codomain : b ≡ y

  joined : ∀ {a b x y} → Fits a b x y → (a ⊔ b) ≡ (x ⊔ y)
  joined (fits refl refl) = refl

  shared : ∀ {a x y} → Fits a a x y → x ≡ y
  shared (fits refl refl) = refl

  specialise : ∀ {x y} → x ≡ y → Fits x x x y
  specialise refl = fits refl refl

module CarrierExample where
  _⊔_ : Bool → Bool → Bool
  false ⊔ y = y
  true ⊔ _ = true

  open CarrierLevels _⊔_ using (Fits; fits; shared)

  data Empty : Set where

  -- Comparing only the total universe would keep both candidates.
  same-join : (true ⊔ true) ≡ (false ⊔ true)
  same-join = refl

  general : Fits false true false true
  general = fits refl refl

  reject-shared : ∀ {a} → Fits a a false true → Empty
  reject-shared evidence with shared evidence
  ... | ()
