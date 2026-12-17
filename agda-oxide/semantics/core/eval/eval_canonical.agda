{-# OPTIONS --safe --without-K #-}

-- The two checks eval_canonical.ml makes before a closed call skips
-- evaluation. A value is closed when no variable or other non-canonical
-- node occurs in it; a definition may be skipped when every definition
-- it reaches is allowed. Canonicity itself, that a closed proof of a type
-- with one nullary constructor reduces to that constructor, is a property
-- of the type theory and is not proved here.
module eval_canonical where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data ⊥ : Set where

-- Values as the check sees them: literals, constructors with fields,
-- variables and everything else that stops the check.
data Value : Set where
  literal : Nat → Value
  constructor′ : Nat → List Value → Value
  var : Nat → Value
  other : Value

mutual
  closed : Value → Bool
  closed (literal _) = true
  closed (constructor′ _ fields) = all-closed fields
  closed (var _) = false
  closed other = false

  all-closed : List Value → Bool
  all-closed [] = true
  all-closed (v ∷ vs) with closed v
  ... | true = all-closed vs
  ... | false = false

-- A value mentions a variable when one occurs anywhere inside it.
mutual
  data Mentions : Value → Set where
    here : ∀ {i} → Mentions (var i)
    inside : ∀ {c fields} → Among fields → Mentions (constructor′ c fields)

  data Among : List Value → Set where
    first : ∀ {v vs} → Mentions v → Among (v ∷ vs)
    later : ∀ {v vs} → Among vs → Among (v ∷ vs)

-- A closed value mentions no variable.
mutual
  closed-sound : ∀ v → closed v ≡ true → Mentions v → ⊥
  closed-sound (literal _) _ ()
  closed-sound (constructor′ _ fields) p (inside m) = all-sound fields p m
  closed-sound (var _) () here
  closed-sound other () _

  all-sound : ∀ vs → all-closed vs ≡ true → Among vs → ⊥
  all-sound [] _ ()
  all-sound (v ∷ vs) p m with closed v in eq
  all-sound (v ∷ vs) p (first m) | true = closed-sound v eq m
  all-sound (v ∷ vs) p (later m) | true = all-sound vs p m
  all-sound (v ∷ vs) () m | false

data Member (x : Nat) : List Nat → Set where
  head : ∀ {xs} → Member x (x ∷ xs)
  tail : ∀ {y xs} → Member x xs → Member x (y ∷ xs)

-- Reachability over the definitions a body names, with a fuel bound as
-- the implementation's budget. Running out refutes.
module Reach (allowed : Nat → Bool) (calls : Nat → List Nat) where
  mutual
    reaches-only : Nat → Nat → Bool
    reaches-only zero _ = false
    reaches-only (suc fuel) d with allowed d
    ... | false = false
    ... | true = every fuel (calls d)

    every : Nat → List Nat → Bool
    every fuel [] = true
    every fuel (d ∷ ds) with reaches-only fuel d
    ... | true = every fuel ds
    ... | false = false

  data Reached : Nat → Nat → Set where
    self : ∀ {d} → Reached d d
    step : ∀ {d e f} → Member e (calls d) → Reached e f → Reached d f

  every-member : ∀ fuel ds {e} → every fuel ds ≡ true → Member e ds →
    reaches-only fuel e ≡ true
  every-member fuel (d ∷ ds) p head with reaches-only fuel d
  every-member fuel (d ∷ ds) p head | true = refl
  every-member fuel (d ∷ ds) () head | false
  every-member fuel (d ∷ ds) p (tail m) with reaches-only fuel d
  every-member fuel (d ∷ ds) p (tail m) | true = every-member fuel ds p m
  every-member fuel (d ∷ ds) () (tail m) | false

  -- A confirmed definition reaches only allowed definitions.
  reaches-sound : ∀ fuel d {f} → reaches-only fuel d ≡ true → Reached d f →
    allowed f ≡ true
  reaches-sound zero d () r
  reaches-sound (suc fuel) d p r with allowed d in ok
  reaches-sound (suc fuel) d () r | false
  reaches-sound (suc fuel) d p self | true = ok
  reaches-sound (suc fuel) d p (step {e = e} m r) | true =
    reaches-sound fuel e (every-member fuel (calls d) p m) r
