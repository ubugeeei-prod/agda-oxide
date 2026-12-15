{-# OPTIONS --safe --without-K #-}

module markup where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)

-- Each child contributes the index of its first token. Empty markup
-- points at the opener, and excess markup at the second child.
data Result : Set where
  root error : Nat → Result

single : Nat → List Nat → Result
single opening [] = error opening
single _ (x ∷ []) = root x
single _ (x ∷ y ∷ xs) = error y

unique-root : ∀ opening children x →
  single opening children ≡ root x → children ≡ x ∷ []
unique-root opening [] x ()
unique-root opening (x ∷ []) .x refl = refl
unique-root opening (x ∷ y ∷ xs) z ()

first-extra : ∀ opening x y xs →
  single opening (x ∷ y ∷ xs) ≡ error y
first-extra opening x y xs = refl
