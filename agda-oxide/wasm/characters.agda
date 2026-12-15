{-# OPTIONS --safe --without-K #-}

module characters where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Char using (primToLower; primToUpper)

-- Supplementary letters lie above the range of one UTF-16 unit.
deseret-lower : primToLower '𐐀' ≡ '𐐨'
deseret-lower = refl

deseret-upper : primToUpper '𐐨' ≡ '𐐀'
deseret-upper = refl

unmapped : primToUpper '.' ≡ '.'
unmapped = refl
