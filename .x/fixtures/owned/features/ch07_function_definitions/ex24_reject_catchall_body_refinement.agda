-- feature: function_definitions/clauses checked as written
-- expect: reject
-- agda-error: f x y != y of type Bool
module ch07_function_definitions.ex24_reject_catchall_body_refinement where

-- Agda checks each clause against its own patterns. In the second clause
-- of `g`, `x` is a variable, so `f x y` does not reduce, although the case
-- tree only reaches that clause when `x` is `false`.

open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

f : Bool → Bool → Bool
f true y = true
f x    y = y

g : ∀ x y → f x y ≡ f x y
g true y = refl
g x    y = h
  where
    h : f x y ≡ y
    h = refl
