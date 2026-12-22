{-# OPTIONS --safe --without-K #-}

module metas_section_levels where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level; _⊔_)

-- Model the constant candidate at a fresh variable and at a record.
-- No uniqueness is claimed among arbitrary dependent functions.
module Section {a : Level} (A : Set a) (point : A) (i : Level) where
  record Fits (f : A → Level) : Set a where
    field
      bound : (x : A) → (f x ⊔ i) ≡ i
      exact : f point ≡ i

  candidate : Fits (λ _ → i)
  candidate = record { bound = λ _ → refl ; exact = refl }

  constant-level : (j : Level) → Fits (λ _ → j) → j ≡ i
  constant-level j evidence = Fits.exact evidence

  same-join : (f : A → Level) → Fits f →
              (x : A) → (f x ⊔ i) ≡ (f point ⊔ i)
  same-join f evidence x rewrite Fits.exact evidence = Fits.bound evidence x
