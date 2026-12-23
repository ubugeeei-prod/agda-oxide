{-# OPTIONS --safe --without-K #-}

module eval_transported_fields where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (just)
open import Agda.Builtin.List using (List; []; _∷_)
open import eval_fields using (module CurriedProjection)

-- A field plan selects a type parameter with a fixed prefix of outer
-- variables. The arguments after it may depend on the point. Applying
-- the entire record and selecting that slot gives the same parameter
-- at every point. The telescope's earlier inputs are unchanged.
module RecordParameter (Point Value : Set) where
  open CurriedProjection Value using (size; read-slot; bind-prefix; _++_; supplied)

  Line = Point → Value

  at : Point → List Line → List Value
  at i [] = []
  at i (f ∷ fs) = f i ∷ at i fs

  constant : List Value → List Line
  constant [] = []
  constant (x ∷ xs) = (λ _ → x) ∷ constant xs

  prefix : ∀ i xs → at i (constant xs) ≡ xs
  prefix i [] = refl
  prefix i (x ∷ xs) rewrite prefix i xs = refl

  level : (universe : List Value → Value) → ∀ i xs →
    universe (at i (constant xs)) ≡ universe xs
  level universe i xs rewrite prefix i xs = refl

  selected : ∀ i xs (line : Line) rest →
    read-slot (bind-prefix (at i (constant xs) ++ at i (line ∷ rest)) [])
              (size (at i rest)) ≡ just (line i)
  selected i xs line rest rewrite prefix i xs = supplied xs (line i) (at i rest) []
