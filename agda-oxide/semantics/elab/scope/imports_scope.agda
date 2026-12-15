{-# OPTIONS --safe --without-K #-}

module imports_scope where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

-- When a module leaves a context, the slots outside the retained
-- prefix become explicit parameters of each definition and telescope.
-- The total number of arguments stays fixed in either representation.
record Signature : Set where
  constructor slots
  field
    prefix arity : ℕ

width : Signature → ℕ
width (slots p a) = p + a

retain : Signature → Signature
retain (slots p a) = slots (suc p) a

retag : ℕ → Signature → Signature
retag zero (slots p a) = slots zero (p + a)
retag (suc level) (slots zero a) = slots zero a
retag (suc level) (slots (suc p) a) = retain (retag level (slots p a))

one-more : ∀ {m n} → m ≡ n → suc m ≡ suc n
one-more refl = refl

same-width : ∀ level s → width (retag level s) ≡ width s
same-width zero (slots p a) = refl
same-width (suc level) (slots zero a) = refl
same-width (suc level) (slots (suc p) a) = one-more (same-width level (slots p a))

unchanged : ∀ p a → retag p (slots p a) ≡ slots p a
unchanged zero a = refl
unchanged (suc p) a rewrite unchanged p a = refl
