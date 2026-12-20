{-# OPTIONS --safe --without-K -Werror #-}

module warning_heads where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A projection elsewhere in the module does not change the fixity of
-- either group of with clauses. The first group splits an argument and
-- omits the parent's hidden pattern. The second repeats its own head.
record Result : Set where
  field value : Nat

empty : Result
empty .Result.value = zero

select : {b : Bool} → Bool → Nat → Nat
select {b} true n with b | Result.value empty
select true zero    | _     | _ = zero
select true (suc n) | false | _ = n
select true (suc n) | true  | _ = suc n
select {b} false n with b | Result.value empty
select {b} false n | false | _ = zero
select {b} false n | true  | _ = n

split : select {false} true 3 ≡ 2
split = refl

repeated : select {true} false 3 ≡ 3
repeated = refl
