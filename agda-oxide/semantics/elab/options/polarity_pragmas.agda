{-# OPTIONS --safe --without-K #-}

module polarity_pragmas where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)

_∨_ : Bool → Bool → Bool
true ∨ _ = true
false ∨ b = b

member : Nat → List Nat → Bool
member x [] = false
member x (y ∷ ys) = (x == y) ∨ member x ys

-- `reject_repeats`: whether a name has already been given a polarity.
rejects : List Nat → List Nat → Bool
rejects seen [] = false
rejects seen (x ∷ xs) = member x seen ∨ rejects (x ∷ seen) xs

reflexive : ∀ n → (n == n) ≡ true
reflexive zero = refl
reflexive (suc n) = reflexive n

∨-true : ∀ b → (b ∨ true) ≡ true
∨-true true = refl
∨-true false = refl

-- A second pragma for a name is rejected, whatever was seen before.
second-rejected : ∀ x seen rest → rejects seen (x ∷ x ∷ rest) ≡ true
second-rejected x seen rest rewrite reflexive x = ∨-true (member x seen)

-- One pragma for each block is accepted.
single-accepted : ∀ x → rejects [] (x ∷ []) ≡ false
single-accepted x = refl
