module records_and_modules where

-- Lesson 4: records, modules, and parameters.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Step 1. A record groups named fields. Each field becomes a projection
-- function, `Point.x : Point → Nat`, in a module named after the record.

record Point : Set where
  constructor point          -- optional: a constructor function
  field
    x : Nat
    y : Bool

origin : Point
origin = record { x = 0 ; y = false }

shifted : Point
shifted = point 5 true

test-project : Point.x shifted ≡ 5
test-project = refl

-- Record update copies a record and changes some fields.
moved : Point
moved = record shifted { x = 7 }

test-update : Point.x moved ≡ 7
test-update = refl

-- `open Point using (x)` brings the projection into scope unqualified.
open Point using (x; y)

test-open : x moved + x origin ≡ 7
test-open = refl

-- Every record is equal to the record of its fields (η for records), by
-- refl, without any case analysis.
eta : (p : Point) → p ≡ point (x p) (y p)
eta p = refl

------------------------------------------------------------------------
-- Step 2. Defining by copatterns: give each field of the result.

nudged : Point → Point
x (nudged p) = suc (x p)
y (nudged p) = y p

------------------------------------------------------------------------
-- Step 3. Records with types and laws as fields. A monoid is a type with
-- an associative operation and a unit. The laws are fields too, so every
-- value of `Monoid` comes with its proofs.

record Monoid : Set₁ where
  field
    Carrier : Set
    _∙_     : Carrier → Carrier → Carrier
    ε       : Carrier
    assoc   : ∀ a b c → (a ∙ b) ∙ c ≡ a ∙ (b ∙ c)
    left    : ∀ a → ε ∙ a ≡ a
    right   : ∀ a → a ∙ ε ≡ a

-- `Set₁` because the record contains a `Set`; lesson 7 explains why.

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-zero : ∀ a → a + zero ≡ a
+-zero zero    = refl
+-zero (suc a) = cong suc (+-zero a)

additive : Monoid
additive = record
  { Carrier = Nat ; _∙_ = _+_ ; ε = 0
  ; assoc = +-assoc ; left = λ a → refl ; right = +-zero }

------------------------------------------------------------------------
-- Step 4. A module with a parameter. Everything inside may use M, and
-- callers instantiate it: `Power additive` is the module for addition.

module Power (M : Monoid) where
  open Monoid M using (Carrier; _∙_; ε; assoc; left)

  -- a ∙ a ∙ … ∙ a, n times.
  power : Carrier → Nat → Carrier
  power a zero    = ε
  power a (suc n) = a ∙ power a n

  -- A law proved once for every monoid.
  power-+ : ∀ a m n → power a (m + n) ≡ power a m ∙ power a n
  power-+ a zero    n = sym (left (power a n))
  power-+ a (suc m) n = trans (cong (a ∙_) (power-+ a m n)) (sym (assoc a (power a m) (power a n)))

-- Instantiate the module and use its contents qualified.
module Sum = Power additive

test-power : Sum.power 3 4 ≡ 12
test-power = refl

------------------------------------------------------------------------
-- Step 5. A second instance: lists under append, the free monoid.

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

module Lists (A : Set) where
  ++-assoc : ∀ (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  ++-[] : ∀ (xs : List A) → xs ++ [] ≡ xs
  ++-[] []       = refl
  ++-[] (x ∷ xs) rewrite ++-[] xs = refl

  monoid : Monoid
  monoid = record
    { Carrier = List A ; _∙_ = _++_ ; ε = []
    ; assoc = ++-assoc ; left = λ xs → refl ; right = ++-[] }

module Repeat = Power (Lists.monoid Bool)

test-repeat : Repeat.power (true ∷ false ∷ []) 2 ≡ true ∷ false ∷ true ∷ false ∷ []
test-repeat = refl

------------------------------------------------------------------------
-- Step 6. `private` hides helpers from users of a module, and `where`
-- attaches local definitions to one clause.

module Squares where
  private
    square : Nat → Nat
    square n = n * n

  sumOfSquares : List Nat → Nat
  sumOfSquares []       = 0
  sumOfSquares (n ∷ ns) = square n + rest
    where
      rest : Nat
      rest = sumOfSquares ns

test-squares : Squares.sumOfSquares (1 ∷ 2 ∷ 3 ∷ []) ≡ 14
test-squares = refl
