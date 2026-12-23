{-# OPTIONS --safe --without-K #-}

module copatterns_sibling_arguments where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

data ⊥ : Set where

-- An argument selects a constructor, or matches every value.
data Pattern : Set where
  any : Pattern
  only : Bool → Pattern

data ⊤ : Set where
  tt : ⊤

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    left-part : A
    right-part : B

Matches : List Pattern → List Bool → Set
Matches [] [] = ⊤
Matches [] (_ ∷ _) = ⊥
Matches (_ ∷ _) [] = ⊥
Matches (any ∷ ps) (_ ∷ bs) = Matches ps bs
Matches (only b ∷ ps) (c ∷ bs) = (b ≡ c) × Matches ps bs

-- Two clauses are disjoint when their first difference is between two
-- constructors.
data Disjoint : List Pattern → List Pattern → Set where
  here : ∀ {ps qs} → Disjoint (only true ∷ ps) (only false ∷ qs)
  flipped : ∀ {ps qs} → Disjoint (only false ∷ ps) (only true ∷ qs)
  there : ∀ {p ps qs} → Disjoint ps qs → Disjoint (p ∷ ps) (p ∷ qs)

-- Then no arguments match both, so a clause can move past the other one.
apart : ∀ {ps qs} bs → Disjoint ps qs → Matches ps bs → Matches qs bs → ⊥
apart [] here () _
apart (true ∷ _) here _ (() , _)
apart (false ∷ _) here (() , _) _
apart [] flipped () _
apart (true ∷ _) flipped (() , _) _
apart (false ∷ _) flipped _ (() , _)
apart [] (there {any} d) () _
apart [] (there {only _} d) () _
apart (_ ∷ bs) (there {any} d) p q = apart bs d p q
apart (_ ∷ bs) (there {only _} d) (_ , p) (_ , q) = apart bs d p q

-- A wildcard takes the variable of its sibling. The branch then binds a name
-- that either clause wrote.
data Name : Set where
  wildcard : Name
  named : Bool → Name

data Aligned : Name → Name → Name → Set where
  same : ∀ {n} → Aligned n n n
  left : ∀ {b} → Aligned (named b) wildcard (named b)
  right : ∀ {b} → Aligned wildcard (named b) (named b)

-- The order of the clauses does not matter for the names of the branch.
swap : ∀ {a b c} → Aligned a b c → Aligned b a c
swap same = same
swap left = right
swap right = left
