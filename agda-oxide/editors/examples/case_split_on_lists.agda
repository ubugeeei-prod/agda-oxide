-- Case split on lists.
--
-- A list is either empty, `[]`, or an element in front of a list,
-- `x ∷ xs`. Splitting a list variable gives both clauses; in the second
-- one the recursive call on `xs` is usually what the hole needs.

module case_split_on_lists where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

module _ {A B : Set} where

  -- 1. Split on `xs`, then count: `zero` for `[]`, and one more than the
  --    length of the tail for `x ∷ xs`.
  length : List A → Nat
  length xs = {! xs !}

  -- 2. Split on `xs`. In the second clause, refine with `_∷_`: the goal
  --    becomes two holes, the new head `f x` and the mapped tail.
  map : (A → B) → List A → List B
  map f xs = {! xs !}

  -- 3. Append by recursion on the first list.
  _++_ : List A → List A → List A
  xs ++ ys = {! xs !}

  -- 4. Not every list has a first element: the result is a `Maybe`.
  head : List A → Maybe A
  head xs = {! xs !}

  -- 5. Reverse with an accumulator: split on `xs` and move its head onto
  --    `acc` in the recursive call.
  reverseOnto : List A → List A → List A
  reverseOnto xs acc = {! xs !}
