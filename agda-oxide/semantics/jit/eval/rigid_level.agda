{-# OPTIONS --safe --without-K #-}

module rigid_level where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Two successors of one live bare rigid. A cell name represents physical
-- identity within its own kind of allocation. The input atom is identical.
data Name : Set where
  first second : Name

record Level : Set where
  constructor wrap
  field
    outer spine pair : Name
    rigid offset : Nat

open Level using (outer; spine; rigid; offset)

ordinary : Nat → Name → Level
ordinary x i = wrap i i i x 1

specialized : Nat → Name → Level
specialized x i = wrap i i first x 1

-- A fragment of matching_captures after entering two distinct singleton
-- environments. One step enters the level and one enters its list. The
-- rigid itself compares by identity. No comparison tests pair identity.
data Result : Set where
  exhausted : Result
  equal : Nat → Result

step : (Nat → Result) → Nat → Result
step k zero = exhausted
step k (suc fuel) = k fuel

enter : Name → Name → (Nat → Result) → Nat → Result
enter first first k = equal
enter second second k = equal
enter first second k = step k
enter second first k = step k

compare : Level → Level → Nat → Result
compare a b = enter (outer a) (outer b) (enter (spine a) (spine b) equal)

record Observation : Set where
  constructor seen
  field
    left left-offset right right-offset : Nat
    comparison : Result

observe : Level → Level → Nat → Observation
observe a b fuel = seen (rigid a) (offset a) (rigid b) (offset b) (compare a b fuel)

preserves : ∀ x fuel →
  observe (specialized x first) (specialized x second) fuel ≡
  observe (ordinary x first) (ordinary x second) fuel
preserves x fuel = refl

-- Reusing the same list or the complete value changes exhaustion.
fresh-spines : ∀ x → compare (ordinary x first) (ordinary x second) 1 ≡ exhausted
fresh-spines x = refl

shared-spine : ∀ x → compare (ordinary x first) (wrap second first first x 1) 1 ≡ equal 0
shared-spine x = refl

shared-outer : ∀ x → compare (ordinary x first) (ordinary x first) 0 ≡ equal 0
shared-outer x = refl

-- Count the pair, singleton and wrapper at each use, starting after the
-- first occurrence. Each additional use saves exactly one allocation.
additional : Nat → Nat → Nat
additional n zero = zero
additional n (suc k) = n + additional n k

plus-one : ∀ a b → suc (a + b) ≡ a + suc b
plus-one zero b = refl
plus-one (suc a) b rewrite plus-one a b = refl

saves : ∀ n → additional 3 n ≡ additional 2 n + n
saves zero = refl
saves (suc n) rewrite saves n | plus-one (additional 2 n) n = refl
