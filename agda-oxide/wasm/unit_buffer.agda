{-# OPTIONS --safe --without-K #-}

module unit_buffer where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)

-- Digits come out of a number least significant first, after whatever the
-- buffer already holds. Reversing from where they start puts them in order
-- and leaves the earlier units alone.
_++_ : List Nat → List Nat → List Nat
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

infixr 5 _++_

reverse-onto : List Nat → List Nat → List Nat
reverse-onto [] done = done
reverse-onto (x ∷ xs) done = reverse-onto xs (x ∷ done)

reverse : List Nat → List Nat
reverse xs = reverse-onto xs []

reverse-from : List Nat → List Nat → List Nat
reverse-from [] rest = reverse rest
reverse-from (_ ∷ start) [] = []
reverse-from (_ ∷ start) (x ∷ rest) = x ∷ reverse-from start rest

keeps-earlier : ∀ earlier digits →
  reverse-from earlier (earlier ++ digits) ≡ earlier ++ reverse digits
keeps-earlier [] digits = refl
keeps-earlier (x ∷ earlier) digits
  rewrite keeps-earlier earlier digits = refl
