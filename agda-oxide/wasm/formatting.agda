{-# OPTIONS --safe --without-K #-}

module formatting where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (primShowString)

-- The escaped scalar 128 must end before the decimal digit 9.
before-digit : primShowString "\128\&9" ≡ "\"\\128\\&9\""
before-digit = refl

before-letter : primShowString "\128a" ≡ "\"\\128a\""
before-letter = refl
