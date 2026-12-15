{-# OPTIONS --safe --without-K #-}

module strings where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import wasm_emit using (units; code-point)

-- A supplementary character uses both units. Advancing by two units
-- after the first pair must leave the second pair intact.
after-pair : List Nat → List Nat
after-pair (_ ∷ _ ∷ rest) = rest
after-pair _ = []

adjacent : List Nat
adjacent = 55349 ∷ 56632 ∷ units 120121

first-letter : code-point adjacent ≡ 120120
first-letter = refl

second-letter : code-point (after-pair adjacent) ≡ 120121
second-letter = refl
