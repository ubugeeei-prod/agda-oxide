{-# OPTIONS --safe --without-K #-}

module synonym_terms where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A pattern synonym used in an expression is the pattern it stands for,
-- read as a term: its constructors applied to what the synonym is applied
-- to. This file uses synonyms that way and states what they are.

data ⊥ : Set where

data Reflects (A : Set) : Bool → Set where
  ofʸ : A → Reflects A true
  ofⁿ : (A → ⊥) → Reflects A false

infix 2 _because_

record Dec (A : Set) : Set where
  constructor _because_
  field
    does : Bool
    proof : Reflects A does

open Dec using (does)

pattern yes a = true because ofʸ a
pattern no ¬a = false because ofⁿ ¬a

-- Applied to all of its arguments, a synonym is its right side at them.
yes-is : ∀ {A : Set} (a : A) → yes a ≡ (true because ofʸ a)
yes-is a = refl

no-is : ∀ {A : Set} (¬a : A → ⊥) → no ¬a ≡ (false because ofⁿ ¬a)
no-is ¬a = refl

-- An argument is checked where the constructors put it: the absurd function
-- below has the type that ofⁿ asks for.
none : Dec ⊥
none = no λ ()

none-does : does none ≡ false
none-does = refl

-- Without its arguments, a synonym is the function of them.
make : {A : Set} → A → Dec A
make = yes

make-is : ∀ {A : Set} (a : A) → make a ≡ yes a
make-is a = refl

-- A hidden parameter that is left out is inferred, and one that is given is
-- used.
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

pattern z<s {n} = s≤s (z≤n {n})

inferred : z<s ≡ s≤s (z≤n {0})
inferred = refl

given : z<s {3} ≡ s≤s (z≤n {3})
given = refl

-- A synonym in the right side of another is expanded where that one is
-- declared.
pattern sz<ss {n} = s≤s (z<s {n})

nested : sz<ss {1} ≡ s≤s (s≤s (z≤n {1}))
nested = refl
