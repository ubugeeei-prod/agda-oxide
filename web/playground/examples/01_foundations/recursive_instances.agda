{-# OPTIONS --safe #-}
module recursive_instances where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- An involution is an operation that undoes itself. Keep the operation
-- and its proof in one record so every implementation obeys the law.
record Involution (A : Set) : Set where
  constructor involution
  field
    flip : A → A
    twice : (x : A) → flip (flip x) ≡ x

negate : Bool → Bool
negate false = true
negate true = false

negate-twice : (b : Bool) → negate (negate b) ≡ b
negate-twice false = refl
negate-twice true = refl

-- Register an implementation for Bool. Opening the record with {{...}}
-- lets Agda search for the record argument of each field.
instance
  switches : Involution Bool
  switches = involution negate negate-twice

open Involution {{...}} using (flip; twice)

-- Compare the ordinary projection with the call that uses search.
explicit : Bool
explicit = Involution.flip switches true

inferred : Bool
inferred = flip true

same-choice : inferred ≡ explicit
same-choice = refl

switched-off : inferred ≡ false
switched-off = refl

-- A second operation also obeys the law. Leave it out of the instance
-- block and pass it explicitly to select it for just one call.
identity : Involution Bool
identity = involution (λ x → x) (λ x → refl)

unchanged : Bool
unchanged = flip {{identity}} true

different-choice : unchanged ≡ true
different-choice = refl

-- {A} is inferred from the list. {{i}} is a local instance supplying both
-- the operation on elements and the induction step's proof about it.
flip-all : {A : Set} {{i : Involution A}} → List A → List A
flip-all [] = []
flip-all (x ∷ xs) = flip x ∷ flip-all xs

flip-all-twice : {A : Set} {{i : Involution A}} (xs : List A) →
  flip-all (flip-all xs) ≡ xs
flip-all-twice [] = refl
flip-all-twice (x ∷ xs) rewrite twice x | flip-all-twice xs = refl

-- To find an instance for a list, first find one for its elements.
instance
  lists : {A : Set} {{i : Involution A}} → Involution (List A)
  lists = involution flip-all flip-all-twice

-- For this grid, search uses lists twice and then switches. Try removing
-- the instance declaration for lists and checking the module again.
grid : List (List Bool)
grid = (true ∷ false ∷ []) ∷ [] ∷ (false ∷ []) ∷ []

flipped : List (List Bool)
flipped = flip grid

check-grid : flipped ≡ ((false ∷ true ∷ []) ∷ [] ∷ (true ∷ []) ∷ [])
check-grid = refl

restore : (rows : List (List Bool)) → flip (flip rows) ≡ rows
restore rows = twice rows
