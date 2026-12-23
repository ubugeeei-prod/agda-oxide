{-# OPTIONS --safe --without-K #-}

module encoding where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; _==_)
open import wasm_emit using (leb)

-- After the Wasm magic and version, the custom section carries a
-- length-prefixed name. Only a following type section completes the marker.
custom-section : List Nat → List Nat
custom-section rest = 0 ∷ 9 ∷ 8 ∷ 97 ∷ 103 ∷ 50 ∷ 111 ∷ 46 ∷ 99 ∷ 108 ∷ 105 ∷ rest

prefix : List Nat → List Nat → Bool
prefix [] _ = true
prefix (_ ∷ _) [] = false
prefix (x ∷ xs) (y ∷ ys) with x == y
... | true = prefix xs ys
... | false = false

marked : List Nat → Bool
marked = prefix (custom-section (1 ∷ []))

body-length : leb 9 ≡ 9 ∷ []
body-length = refl

complete : (rest : List Nat) → marked (custom-section (1 ∷ rest)) ≡ true
complete rest = refl

truncated : marked (custom-section []) ≡ false
truncated = refl
