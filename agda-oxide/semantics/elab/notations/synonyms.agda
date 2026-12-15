{-# OPTIONS --safe --without-K #-}

module synonyms where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

data LeftBox : Set where
  left-box : ℕ → LeftBox

data RightBox : Set where
  right-box : ℕ → RightBox

pattern boxed x = left-box x
pattern boxed y = right-box y

unbox-left : LeftBox → ℕ
unbox-left (boxed x) = x

unbox-right : RightBox → ℕ
unbox-right (boxed y) = y

boxed-left-β : unbox-left (boxed (suc zero)) ≡ suc zero
boxed-left-β = refl

boxed-right-β : unbox-right (boxed zero) ≡ zero
boxed-right-β = refl

-- A pattern synonym stands for a pattern with a variable for each of its
-- parameters. Using it puts what it is applied to in place of the variables.

infixl 7 _·_

data Pattern : Set where
  var : ℕ → Pattern
  wild : Pattern
  con : ℕ → Pattern
  _·_ : Pattern → Pattern → Pattern

instantiate : (ℕ → Pattern) → Pattern → Pattern
instantiate σ (var x) = σ x
instantiate σ wild = wild
instantiate σ (con c) = con c
instantiate σ (p · q) = instantiate σ p · instantiate σ q

-- Applied to its own parameters, a synonym is the pattern it was declared
-- to be.
instantiate-id : ∀ p → instantiate var p ≡ p
instantiate-id (var x) = refl
instantiate-id wild = refl
instantiate-id (con c) = refl
instantiate-id (p · q) rewrite instantiate-id p | instantiate-id q = refl

-- A synonym without parameters is the same pattern wherever it is used.
data Closed : Pattern → Set where
  wild : Closed wild
  con : ∀ c → Closed (con c)
  _·_ : ∀ {p q} → Closed p → Closed q → Closed (p · q)

instantiate-closed : ∀ σ {p} → Closed p → instantiate σ p ≡ p
instantiate-closed σ wild = refl
instantiate-closed σ (con c) = refl
instantiate-closed σ (p · q)
  rewrite instantiate-closed σ p | instantiate-closed σ q = refl

-- A synonym whose right side uses another synonym: expanding the inner one
-- where it is declared and the outer one where it is used is one
-- substitution.
instantiate-compose : ∀ σ τ p →
  instantiate τ (instantiate σ p) ≡ instantiate (λ x → instantiate τ (σ x)) p
instantiate-compose σ τ (var x) = refl
instantiate-compose σ τ wild = refl
instantiate-compose σ τ (con c) = refl
instantiate-compose σ τ (p · q)
  rewrite instantiate-compose σ τ p | instantiate-compose σ τ q = refl

-- Matching arguments with parameters. A parameter is explicit (true) or
-- hidden (false), and so is an argument. A hidden parameter takes a hidden
-- argument when the next argument is one and is left out otherwise. The
-- answer is the number of explicit parameters that got no argument, or
-- nothing when the arguments do not fit.

bump : Maybe ℕ → Maybe ℕ
bump nothing = nothing
bump (just n) = just (suc n)

align : List Bool → List Bool → Maybe ℕ
align [] [] = just 0
align [] (a ∷ as) = nothing
align (true ∷ ps) [] = bump (align ps [])
align (false ∷ ps) [] = align ps []
align (true ∷ ps) (true ∷ as) = align ps as
align (true ∷ ps) (false ∷ as) = nothing
align (false ∷ ps) (false ∷ as) = align ps as
align (false ∷ ps) (true ∷ as) = align ps (true ∷ as)

explicits : List Bool → ℕ
explicits [] = 0
explicits (true ∷ ps) = suc (explicits ps)
explicits (false ∷ ps) = explicits ps

replicate : ℕ → List Bool
replicate zero = []
replicate (suc n) = true ∷ replicate n

-- Used without arguments, a synonym lacks each explicit parameter and
-- leaves out each hidden one.
none-given : ∀ ps → align ps [] ≡ just (explicits ps)
none-given [] = refl
none-given (true ∷ ps) rewrite none-given ps = refl
none-given (false ∷ ps) = none-given ps

-- Explicit arguments pass over a hidden parameter.
passes : ∀ ps n → align (false ∷ ps) (replicate n) ≡ align ps (replicate n)
passes ps zero = refl
passes ps (suc n) = refl

-- Given one explicit argument for each explicit parameter, nothing is
-- missing, however many hidden parameters lie between.
all-given : ∀ ps → align ps (replicate (explicits ps)) ≡ just 0
all-given [] = refl
all-given (true ∷ ps) = all-given ps
all-given (false ∷ ps) rewrite passes ps (explicits ps) = all-given ps

-- One argument more than that does not fit.
too-many : ∀ ps → align ps (replicate (suc (explicits ps))) ≡ nothing
too-many [] = refl
too-many (true ∷ ps) = too-many ps
too-many (false ∷ ps) = too-many ps
