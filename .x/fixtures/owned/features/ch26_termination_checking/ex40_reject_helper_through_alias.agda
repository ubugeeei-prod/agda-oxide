-- feature: termination_checking/where helpers
-- expect: reject
-- agda-error: Termination checking failed for the following functions
module ch26_termination_checking.ex40_reject_helper_through_alias where

-- The where helper `cut` passes the as-pattern variable `rest` and its
-- component `ys` back to `split`. Agda's call graph does not relate the
-- helper's copies of these variables to the enclosing patterns, so it
-- rejects the definition although every call is structurally smaller.

open import Agda.Builtin.Bool
open import Agda.Builtin.List

reverse : {A : Set} → List A → List A → List A
reverse [] acc = acc
reverse (x ∷ xs) acc = reverse xs (x ∷ acc)

split : List Bool → List Bool → List (List Bool)
split acc [] = reverse acc [] ∷ []
split acc (y ∷ []) = reverse (y ∷ acc) [] ∷ []
split acc (y ∷ rest@(z ∷ ys)) = cut y z
  where
  cut : Bool → Bool → List (List Bool)
  cut true _ = split (z ∷ acc) ys
  cut false true = reverse acc [] ∷ split [] rest
  cut false false = split (y ∷ acc) rest
