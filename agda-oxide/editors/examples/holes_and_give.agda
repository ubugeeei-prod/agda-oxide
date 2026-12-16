-- Holes, goals and give.
--
-- A question mark `?` or a bracket `{! !}` is a hole: a part of the
-- program you have not written yet. The checker accepts everything around
-- it and tells you, for each hole, its goal (the type the missing
-- expression must have) and its context (the variables you may use).
-- A file with holes never counts as checked; every hole must be filled.
--
-- Commands (VS Code / Emacs keys; the playground has buttons):
--   Goal and context   Ctrl+C Ctrl+,     show the goal under the cursor
--   Give               Ctrl+C Ctrl+Space replace the hole by its contents
--   Refine             Ctrl+C Ctrl+R     give a function or constructor and
--                                        make holes for its arguments
--   Auto               Ctrl+C Ctrl+A     search for a fill that checks

module holes_and_give where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Bool using (Bool; true; false)

-- 1. The goal is `Nat` and the context has `n : Nat`. Type `n` into the
--    hole, between `{!` and `!}`, and give it.
same : Nat → Nat
same n = {! !}

-- 2. Give a whole expression: the successor of the successor of `n`.
twoMore : Nat → Nat
twoMore n = {! !}

-- 3. Refine with `suc`: the hole becomes `suc ?`, with a new hole of
--    goal `Nat` for the argument. Then give `n` there.
next : Nat → Nat
next n = {! suc !}

-- 4. Refine an empty hole whose goal is a function type: refine
--    introduces the argument as `λ x → ?`.
square : Nat → Nat
square = ?

-- 5. Several variables are in the context. Any of them fits the goal
--    `Bool`; which one makes `pick` choose its first argument?
pick : Bool → Bool → Bool
pick first second = ?

-- 6. Holes may sit anywhere an expression may: here, an argument.
sum3 : Nat → Nat → Nat → Nat
sum3 a b c = a + {! !}
