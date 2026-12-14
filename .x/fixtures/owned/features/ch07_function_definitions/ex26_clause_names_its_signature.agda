-- feature: function_definitions/general form
-- expect: accept
module ch07_function_definitions.ex26_clause_names_its_signature where

-- A clause belongs to a signature of its block when its left-hand side
-- names the function, even as an operator between two patterns or after
-- another signature. A definition without patterns and a function in a
-- let need no signature.

data N : Set where
  zero : N
  suc  : N → N

_+_ : N → N → N
double : N → N

zero  + m = m
suc n + m = suc (n + m)

double n = n + n

two = suc (suc zero)

four : N
four = let twice x = x + x in twice two
