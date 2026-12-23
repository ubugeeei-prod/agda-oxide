{-# OPTIONS --safe --without-K #-}

module head_build where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)

-- Operands that do not wait are checked before the result is compared. The
-- others are checked while the application is built. When checking an operand
-- is a function of the operand, the choice of phase cannot change the
-- application. The implementation's checks also solve metavariables, which
-- this model omits.
module TwoPhases {Term Operand : Set}
  (apply : Term → Term → Term)
  (check : Operand → Term)
  (waits : Operand → Bool) where

  record Entry : Set where
    constructor entry
    field
      operand : Operand
      checked : Maybe Term

  prepare-one : Bool → Operand → Entry
  prepare-one true operand = entry operand nothing
  prepare-one false operand = entry operand (just (check operand))

  prepare : List Operand → List Entry
  prepare [] = []
  prepare (operand ∷ rest) = prepare-one (waits operand) operand ∷ prepare rest

  argument : Entry → Term
  argument (entry operand nothing) = check operand
  argument (entry _ (just term)) = term

  finish : Term → List Entry → Term
  finish term [] = term
  finish term (first ∷ rest) = finish (apply term (argument first)) rest

  in-order : Term → List Operand → Term
  in-order term [] = term
  in-order term (first ∷ rest) = in-order (apply term (check first)) rest

  same-argument : ∀ delayed operand →
    argument (prepare-one delayed operand) ≡ check operand
  same-argument true _ = refl
  same-argument false _ = refl

  same-application : ∀ term operands →
    finish term (prepare operands) ≡ in-order term operands
  same-application term [] = refl
  same-application term (first ∷ rest)
    rewrite same-argument (waits first) first =
    same-application (apply term (check first)) rest
