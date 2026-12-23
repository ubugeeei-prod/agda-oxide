{-# OPTIONS --safe --without-K #-}

module unify_rigid_support where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- The early answer of [within] before [rigid_outside] unfolds a call. A
-- term is a variable, a constructor or a call with its arguments. A call
-- reduces to a term whose variables come from the arguments, stated here as
-- a template that selects among them. The model leaves out binders,
-- metavariables and the node limit; reaching the limit answers [false].
data Term (Var : Set) : Set where
  var : Var → Term Var
  node : List (Term Var) → Term Var

data Template : Set where
  pick : Template
  build : List Template → Template

module Support (Var : Set) (allowed : Var → Bool) where

  _∧_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ _ = false

  within : Term Var → Bool
  all-within : List (Term Var) → Bool
  within (var x) = allowed x
  within (node ts) = all-within ts
  all-within [] = true
  all-within (t ∷ ts) = within t ∧ all-within ts

  -- Unfolding a call of one argument substitutes it for every hole.
  unfold : Template → Term Var → Term Var
  unfold-all : List Template → Term Var → List (Term Var)
  unfold pick a = a
  unfold (build ps) a = node (unfold-all ps a)
  unfold-all [] a = []
  unfold-all (p ∷ ps) a = unfold p a ∷ unfold-all ps a

  both : {a b : Bool} → a ≡ true → b ≡ true → (a ∧ b) ≡ true
  both refl refl = refl

  -- Arguments without a forbidden variable leave none in the reduct.
  sound : (p : Template) (a : Term Var)
    → within a ≡ true → within (unfold p a) ≡ true
  sound-all : (ps : List Template) (a : Term Var)
    → within a ≡ true → all-within (unfold-all ps a) ≡ true
  sound pick a h = h
  sound (build ps) a h = sound-all ps a h
  sound-all [] a h = refl
  sound-all (p ∷ ps) a h = both (sound p a h) (sound-all ps a h)
