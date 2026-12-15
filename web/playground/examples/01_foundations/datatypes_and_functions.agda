module datatypes_and_functions where

-- Lesson 1: data types, functions, and pattern matching.
--
-- An Agda file is a module. Its name must match the file name, so this
-- module is called `datatypes_and_functions`. The `where` after the name opens
-- the module's body; everything below is indented at the same level.
--
-- Agda has very little built in. Even the natural numbers come from a
-- library module, and we import exactly the names we use:

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

-- `Nat` has two constructors: `zero`, and `suc n`, the successor of n.
-- The literals 0, 1, 2, … are shorthand for zero, suc zero, …

------------------------------------------------------------------------
-- Step 1. Declare a data type by listing its constructors and their types.

data Bool : Set where
  true  : Bool
  false : Bool

-- `Set` is the type of (small) types. `Bool : Set` says Bool is a type.

data Weekday : Set where
  monday tuesday wednesday thursday friday saturday sunday : Weekday

------------------------------------------------------------------------
-- Step 2. Define a function by giving its type and one equation per case.
-- Agda checks that the cases cover every constructor.

not : Bool → Bool
not true  = false
not false = true

weekend : Weekday → Bool
weekend saturday = true
weekend sunday   = true
weekend _        = false     -- `_` matches anything not matched above

tomorrow : Weekday → Weekday
tomorrow monday    = tuesday
tomorrow tuesday   = wednesday
tomorrow wednesday = thursday
tomorrow thursday  = friday
tomorrow friday    = saturday
tomorrow saturday  = sunday
tomorrow sunday    = monday

------------------------------------------------------------------------
-- Step 3. Functions of several arguments take them one at a time:
-- `A → B → C` means `A → (B → C)`.

and : Bool → Bool → Bool
and true  b = b
and false _ = false

-- An underscore in a name marks where the arguments go. `_||_` is used as
-- `a || b`. The `infixr` line gives its precedence and grouping.

infixr 5 _||_

_||_ : Bool → Bool → Bool
true  || _ = true
false || b = b

------------------------------------------------------------------------
-- Step 4. Recursion. A function may call itself on a structurally smaller
-- argument; that guarantees it terminates, which Agda checks.

double : Nat → Nat
double zero    = zero
double (suc n) = suc (suc (double n))

plus : Nat → Nat → Nat
plus zero    n = n
plus (suc m) n = suc (plus m n)

-- Two recursive calls are fine, as long as each one is on smaller input.
fib : Nat → Nat
fib zero          = 0
fib (suc zero)    = 1
fib (suc (suc n)) = plus (fib n) (fib (suc n))

-- Pattern matching may look at several arguments at once.
equal : Nat → Nat → Bool
equal zero    zero    = true
equal (suc m) (suc n) = equal m n
equal _       _       = false

------------------------------------------------------------------------
-- Step 5. Lists: a data type with a parameter A, the type of the elements.

infixr 5 _∷_

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

-- `{A : Set}` is an implicit argument: Agda works out A from the list.
-- Lesson 2 explains implicit arguments in detail.
length : {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

-- An anonymous function is written with λ.
doubled : List Nat
doubled = map (λ n → double n) (1 ∷ 2 ∷ 3 ∷ [])

------------------------------------------------------------------------
-- Step 6. Run the functions. `a ≡ b` is the type of proofs that a equals b,
-- and `refl` proves it when both sides compute to the same value. Lesson 3
-- is about such proofs; here they act as tests that Agda checks.

test-not : not (not true) ≡ true
test-not = refl

test-weekend : weekend (tomorrow friday) ≡ true
test-weekend = refl

test-or : false || weekend monday || true ≡ true
test-or = refl

test-fib : fib 10 ≡ 55
test-fib = refl

test-map : doubled ≡ 2 ∷ 4 ∷ 6 ∷ []
test-map = refl

test-length : length doubled ≡ 3
test-length = refl

-- Try it: change one of the expected values above and check again. Agda
-- reports the two sides that differ.
