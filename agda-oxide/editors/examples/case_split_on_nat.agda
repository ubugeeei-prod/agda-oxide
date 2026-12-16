-- Case split on natural numbers and booleans.
--
-- Put a variable's name in a hole that fills a whole right-hand side and
-- case split (Ctrl+C Ctrl+C): the clause is replaced by one clause per
-- constructor of the variable's type, each with a new hole. Constructors
-- with fields get fresh variable names, as `suc n` below.

module case_split_on_nat where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)

-- 1. Split on `b`: one clause for `true`, one for `false`. Then give
--    the opposite constructor in each.
not : Bool → Bool
not b = {! b !}

-- 2. Split on the first argument only. When it is `true` the answer is
--    the second argument; when it is `false` it is `false`.
_&&_ : Bool → Bool → Bool
a && b = {! a !}

-- 3. Split on `n`. Zero has no predecessor; give `zero` for it.
pred : Nat → Nat
pred n = {! n !}

-- 4. Recursion: after the split, the clause for `suc n` may call
--    `double n` on the smaller number.
double : Nat → Nat
double n = {! n !}

-- 5. Addition by recursion on the first argument.
plus : Nat → Nat → Nat
plus m n = {! m !}

-- 6. Split on two variables at once by naming both: four clauses.
both : Bool → Bool → Bool
both a b = {! a b !}
