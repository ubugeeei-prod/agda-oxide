{-# OPTIONS --safe --without-K #-}

module partial_spines where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)

-- One inspection fixes the interpretation of a captured argument graph.
-- The driver must establish that the ordered inputs determine the read,
-- including its replay flag. The current continuation can still ask for
-- solving. Fuel and depth guards are separate implementation obligations.
module Inspection (Graph Input State : Set)
                  (denote : Graph → Input) (initial : State) where

  record Key : Set where
    constructor key
    field
      head level : Nat
      left right : Graph

  record Outcome : Set where
    constructor result
    field
      passed replay : Bool
      state : State

  module Table (read : Nat → Nat → Input → Input → Outcome) where
    run : Key → Outcome
    run (key h l a b) = read h l (denote a) (denote b)

    record Entry : Set where
      constructor saved
      field
        source : Key
        completed : run source ≡ result true false initial

    -- A bucket, head or matching left argument alone cannot witness a hit.
    data Same : Key → Key → Set where
      both : ∀ {h l a b x y} → denote a ≡ denote x → denote b ≡ denote y →
             Same (key h l a b) (key h l x y)

    data Hit (target : Key) : List Entry → Set where
      here : ∀ {e rest} → Same (Entry.source e) target → Hit target (e ∷ rest)
      later : ∀ {e rest} → Hit target rest → Hit target (e ∷ rest)

    agree : ∀ {x y} → Same x y → run x ≡ run y
    agree (both a b) rewrite a | b = refl

    sym : ∀ {a b : Outcome} → a ≡ b → b ≡ a
    sym refl = refl

    success : ∀ {k entries} → Hit k entries → run k ≡ result true false initial
    success (here {e} same) rewrite sym (agree same) = Entry.completed e
    success (later witness) = success witness

    resume : ∀ {k entries} → Hit k entries → ∀ {A : Set} (next : Outcome → A) →
             next (run k) ≡ next (result true false initial)
    resume hit next rewrite success hit = refl
