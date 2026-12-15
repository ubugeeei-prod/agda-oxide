{-# OPTIONS --safe #-}
module truth_tables where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- A table with n inputs takes one Boolean at a time. Choosing the first
-- input leaves a table with one fewer input. At zero we have the output.
Table : Nat → Set
Table zero = Bool
Table (suc n) = Bool → Table n

-- What does it mean for two tables to agree? Their outputs must be equal
-- for every choice of the inputs.
Agree : (n : Nat) → Table n → Table n → Set
Agree zero a b = a ≡ b
Agree (suc n) f g = (x : Bool) → Agree n (f x) (g x)

infixr 6 _∧_
infixr 5 _∨_

_∧_ : Bool → Bool → Bool
false ∧ b = false
true  ∧ b = b

_∨_ : Bool → Bool → Bool
false ∨ b = b
true  ∨ b = true

-- Test both choices at each input. Equal tables take 2^n comparisons,
-- so use small arities in the playground.
check : (n : Nat) → Table n → Table n → Bool
check zero false false = true
check zero false true = false
check zero true false = false
check zero true true = true
check (suc n) f g = check n (f false) (g false) ∧ check n (f true) (g true)

-- A successful conjunction gives evidence for each branch.
left : (a b : Bool) → a ∧ b ≡ true → a ≡ true
left false b ()
left true b p = refl

right : (a b : Bool) → a ∧ b ≡ true → b ≡ true
right false b ()
right true b p = p

-- Reflection turns one successful computation into a proof that accepts
-- arbitrary inputs. The next input selects the branch of the proof.
reflect : (n : Nat) (f g : Table n) → check n f g ≡ true → Agree n f g
reflect zero false false p = refl
reflect zero false true ()
reflect zero true false ()
reflect zero true true p = refl
reflect (suc n) f g p false =
  reflect n (f false) (g false)
    (left (check n (f false) (g false)) (check n (f true) (g true)) p)
reflect (suc n) f g p true =
  reflect n (f true) (g true)
    (right (check n (f false) (g false)) (check n (f true) (g true)) p)

-- Conversely, a proof for all inputs supplies proofs for both choices.
complete : (n : Nat) (f g : Table n) → Agree n f g → check n f g ≡ true
complete zero false .false refl = refl
complete zero true .true refl = refl
complete (suc n) f g p
  rewrite complete n (f false) (g false) (p false)
        | complete n (f true) (g true) (p true) = refl

-- One switch enables either of two signals. We can put the switch on
-- each signal separately and still get the same output.
shared separate : Table 3
shared enabled a b = enabled ∧ (a ∨ b)
separate enabled a b = (enabled ∧ a) ∨ (enabled ∧ b)

-- Here the second signal passes through even when the switch is off.
bypass : Table 3
bypass enabled a b = (enabled ∧ a) ∨ b

-- Try replacing separate with bypass in same-output. Which proof fails?
same-output : Bool
same-output = check 3 shared separate

accepted : same-output ≡ true
accepted = refl

all-inputs : (enabled a b : Bool) → shared enabled a b ≡ separate enabled a b
all-inputs = reflect 3 shared separate accepted

-- One input is enough to see why the second comparison fails.
same-with-bypass : Bool
same-with-bypass = check 3 shared bypass

rejected : same-with-bypass ≡ false
rejected = refl

switch-off : shared false false true ≡ false
switch-off = refl

signal-leaks : bypass false false true ≡ true
signal-leaks = refl
