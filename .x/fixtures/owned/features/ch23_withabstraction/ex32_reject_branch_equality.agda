{-# OPTIONS --safe --without-K #-}
-- feature: with_abstraction/pattern lambdas use the source clause context
-- expect: reject
-- agda-error: x != y of type Bool
module ch23_withabstraction.ex32_reject_branch_equality where

-- The final branch has a proof of x ≡ y, but has not matched it against
-- refl. Checking the lambda after the first branch's split would accept it.

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)

data Empty : Set where

data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → Empty) → Dec A

use : (x y : Bool) → (Bool → x ≡ y) → Bool
use x y proof = x

choose : (x y : Bool) → Dec (x ≡ y) → Bool → Bool
choose x y d b with d | b
... | yes refl | true = true
... | no unequal | _ = false
... | yes known | false = use x y (λ { true → refl ; false → refl })
