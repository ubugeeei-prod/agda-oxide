{-# OPTIONS --safe --without-K #-}

module instructions where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; _+_; _*_; _-_; _<_)

-- The immediate of [i32.const] is signed: bit 6 of its last byte extends
-- the number, so 64 takes a second byte and -1 takes one.
last : Bool → Nat → Int
last true n = pos n
last false n = negsuc (127 - n)

above : Nat → Int → Int
above low (pos n) = pos (low + 128 * n)
above low (negsuc n) = negsuc ((127 - low) + 128 * n)

decode : List Nat → Int
continue : Bool → Nat → List Nat → Int

decode [] = pos 0
decode (byte ∷ rest) = continue (byte < 128) byte rest

continue true byte _ = last (byte < 64) byte
continue false byte rest = above (byte - 128) (decode rest)

largest-in-one : decode (63 ∷ []) ≡ pos 63
largest-in-one = refl

smallest-in-two : decode (192 ∷ 0 ∷ []) ≡ pos 64
smallest-in-two = refl

minus-one : decode (127 ∷ []) ≡ negsuc 0
minus-one = refl

minus-hundred-twenty-eight : decode (128 ∷ 127 ∷ []) ≡ negsuc 127
minus-hundred-twenty-eight = refl
