{-# OPTIONS --safe --without-K #-}

module readers where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import wasm_emit using (payload)

-- After excluding the character mark, kind 1 denotes a Boolean and
-- kind 0 denotes a small natural. The Boolean payloads are 0 and 1.
unmarked-kind : Nat → Nat
unmarked-kind zero = 1
unmarked-kind (suc zero) = 1
unmarked-kind (suc (suc n)) = 0

natural-kind : (n : Nat) → unmarked-kind (payload n) ≡ 0
natural-kind n = refl

true-kind : unmarked-kind 1 ≡ 1
true-kind = refl

false-kind : unmarked-kind 0 ≡ 1
false-kind = refl
