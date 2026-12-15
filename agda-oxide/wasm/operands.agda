{-# OPTIONS --safe --without-K #-}

module operands where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; _+_)
open import wasm_emit using (payload; of-payload; payload-add; cong; _∸_)

-- The inline sum removes one copy of the bias. The mathematical result
-- also supplies the value to promote if the sum no longer fits.
add-value : (x y : Nat) →
  of-payload ((payload x + payload y) ∸ 2) ≡ x + y
add-value x y = cong of-payload (payload-add x y)

first-promotion : 536870911 + 536870911 ≡ 1073741822
first-promotion = refl
