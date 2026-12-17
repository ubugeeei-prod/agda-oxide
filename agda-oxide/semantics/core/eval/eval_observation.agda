{-# OPTIONS --safe --without-K #-}

module eval_observation where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- The evaluator supplies the mode-dependent test and the reduct of
-- each retained operand. Model a field as an argument and a projection
-- as a cell that never needs a reduct.
module ObservedOperands (V P : Set) (glued : V → Bool) (force : V → V) where
  data Cell : Set where
    argument : V → Cell
    projection : P → Cell

  needs : Cell → Bool
  needs (argument v) = glued v
  needs (projection _) = false

  observe : Cell → Cell
  observe (argument v) with glued v
  ... | true = argument (force v)
  ... | false = argument v
  observe (projection p) = projection p

  direct : List Cell → List Cell
  direct [] = []
  direct (c ∷ cs) = observe c ∷ direct cs

  any : List Cell → Bool
  any [] = false
  any (c ∷ cs) with needs c
  ... | true = true
  ... | false = any cs

  unchanged : ∀ cs → any cs ≡ false → direct cs ≡ cs
  unchanged [] _ = refl
  unchanged (projection p ∷ cs) eq rewrite unchanged cs eq = refl
  unchanged (argument v ∷ cs) eq with glued v
  ... | true with eq
  ...   | ()
  unchanged (argument v ∷ cs) eq | false rewrite unchanged cs eq = refl

  shared : List Cell → List Cell
  shared cs with any cs
  ... | true = direct cs
  ... | false = cs

  agrees : ∀ cs → direct cs ≡ shared cs
  agrees cs with any cs in eq
  ... | true = refl
  ... | false = unchanged cs eq
