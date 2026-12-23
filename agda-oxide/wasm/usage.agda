{-# OPTIONS --safe --without-K #-}

module usage where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc; _==_)

member : Nat → List Nat → Bool
at : Bool → Nat → List Nat → Bool

member _ [] = false
member key (x ∷ xs) = at (key == x) key xs

at true _ _ = true
at false key xs = member key xs

-- [use] keeps the keys in reverse order of their first use, and a key's
-- slot is the number of keys before it.
use : Nat → List Nat → List Nat
add : Bool → Nat → List Nat → List Nat

use key keys = add (member key keys) key keys

add true _ keys = keys
add false key keys = key ∷ keys

length : List Nat → Nat
length [] = 0
length (_ ∷ keys) = suc (length keys)

-- A known key changes nothing, so its slot stays; a new one takes the next.
known : ∀ key keys → member key keys ≡ true → use key keys ≡ keys
known key keys found rewrite found = refl

fresh : ∀ key keys → member key keys ≡ false →
  length (use key keys) ≡ suc (length keys)
fresh key keys absent rewrite absent = refl
