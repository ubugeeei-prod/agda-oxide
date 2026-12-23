{-# OPTIONS --safe --without-K #-}

module section_waits where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- A section omits one operand of a binary operator. Waiting to check it
-- must not change what it means, wherever the hole is.
data Side : Set where
  before after : Side

module _ {A : Set} (op : A → A → A) where
  section : Side → A → A → A
  section before given omitted = op omitted given
  section after given omitted = op given omitted

  operands : Side → A → A → List A
  operands before given omitted = omitted ∷ given ∷ []
  operands after given omitted = given ∷ omitted ∷ []

  apply : List A → A → A
  apply (x ∷ y ∷ []) _ = op x y
  apply _ other = other

  -- Applying the section later agrees with applying the operator to both
  -- operands in the order in which they are written.
  later : ∀ side given omitted other →
    apply (operands side given omitted) other ≡ section side given omitted
  later before given omitted other = refl
  later after given omitted other = refl
