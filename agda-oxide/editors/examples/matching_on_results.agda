-- `with`: matching on intermediate results.
--
-- `f x with e` adds the value of `e` as an extra pattern, so the
-- clauses below can match on it with `... | pattern`. Every goal that
-- mentions `e` sees the pattern instead, which is what makes proofs about
-- such functions go through.

module matching_on_results where

open import Agda.Builtin.Nat using (Nat; zero; suc; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

module _ {A : Set} where

  -- 1. Keep the elements that satisfy `p`. In the `x ∷ xs` case, `with`
  --    asks `p x`; fill both branches.
  filter : (A → Bool) → List A → List A
  filter p [] = []
  filter p (x ∷ xs) with p x
  ... | true  = ?
  ... | false = ?

-- 2. The larger of two numbers, by asking `m < n`.
max : Nat → Nat → Nat
max m n with m < n
... | true  = ?
... | false = ?

-- 3. A proof about a `with` function uses the same `with`. Here `m < m`
--    is asked once more, and in each branch `larger m m` has computed to
--    `m`, so `refl` fits.
larger : Nat → Nat → Nat
larger m n with m < n
... | true  = n
... | false = m

larger-self : (m : Nat) → larger m m ≡ m
larger-self m with m < m
... | true  = {! !}
... | false = {! !}
