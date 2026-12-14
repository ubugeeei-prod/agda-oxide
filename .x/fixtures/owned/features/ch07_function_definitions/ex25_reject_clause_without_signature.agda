-- feature: function_definitions/general form
-- expect: reject
-- agda-error: [MissingTypeSignature.Function]
module ch07_function_definitions.ex25_reject_clause_without_signature where

-- A clause with patterns needs a type signature for its name. Agda finds
-- the missing signature while it reads the whole module, before it checks
-- `pred`, so the incomplete `pred` is not what it reports.

data N : Set where
  zero : N
  suc  : N → N

pred : N → N
pred zero = zero

half (suc (suc n)) = n
