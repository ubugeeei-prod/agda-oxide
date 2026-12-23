{-# OPTIONS --safe --without-K #-}

module clauses_split where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- The outcome of unifying a constructor's indices with those of the value.
data Outcome : Set where
  excluded refined undecided : Outcome

data Branch : Set where
  closed compiled : Branch

-- An absurd pattern compiles no branch at all. Otherwise only the refined
-- constructors have one.
branch : Bool → Outcome → Branch
branch true _ = closed
branch false refined = compiled
branch false excluded = closed
branch false undecided = closed

infixr 6 _∧_

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

-- The check before compiling: an absurd pattern needs every constructor
-- excluded, and any other pattern needs every constructor decided.
accepts : Bool → Outcome → Bool
accepts _ undecided = false
accepts _ excluded = true
accepts absurd refined with absurd
... | true = false
... | false = true

data Closes-Only-Excluded : Outcome → Branch → Set where
  no-case : Closes-Only-Excluded excluded closed
  case : Closes-Only-Excluded refined compiled

-- After the check, a constructor is left without a branch only when no value
-- of the matched type is built by it. No missing case is hidden.
closed-is-excluded : ∀ absurd outcome → accepts absurd outcome ≡ true →
  Closes-Only-Excluded outcome (branch absurd outcome)
closed-is-excluded true excluded _ = no-case
closed-is-excluded false excluded _ = no-case
closed-is-excluded false refined _ = case
closed-is-excluded true refined ()
closed-is-excluded true undecided ()
closed-is-excluded false undecided ()

accepts-all : Bool → List Outcome → Bool
accepts-all _ [] = true
accepts-all absurd (outcome ∷ rest) =
  accepts absurd outcome ∧ accepts-all absurd rest

data All (P : Outcome → Set) : List Outcome → Set where
  [] : All P []
  _∷_ : ∀ {o os} → P o → All P os → All P (o ∷ os)

all-closed-are-excluded : ∀ absurd outcomes →
  accepts-all absurd outcomes ≡ true →
  All (λ o → Closes-Only-Excluded o (branch absurd o)) outcomes
all-closed-are-excluded absurd [] _ = []
all-closed-are-excluded absurd (o ∷ rest) p
  with accepts absurd o | closed-is-excluded absurd o
... | true | q = q refl ∷ all-closed-are-excluded absurd rest p
