{-# OPTIONS --safe --without-K #-}

module unify_path_lines where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Model a line by its values at the two endpoints of the interval.
module ReversedLine {A : Set} where
  Line : Set
  Line = Bool → A

  flip : Bool → Bool
  flip false = true
  flip true = false

  -- Solving [?p (~ i) = v i] reads the candidate at the reversed point.
  reflected : Line → Line
  reflected v i = v (flip i)

  replay : (v : Line) (i : Bool) → reflected v (flip i) ≡ v i
  replay v false = refl
  replay v true = refl

  -- The candidate starts where the line ends, so its declared endpoints
  -- must be exchanged.
  start : (v : Line) → reflected v false ≡ v true
  start v = refl

  end : (v : Line) → reflected v true ≡ v false
  end v = refl

  -- Agreement at both reversed points determines every such solution.
  unique : (p v : Line) → (∀ i → p (flip i) ≡ v i) →
           ∀ i → p i ≡ reflected v i
  unique p v same false = same true
  unique p v same true = same false
