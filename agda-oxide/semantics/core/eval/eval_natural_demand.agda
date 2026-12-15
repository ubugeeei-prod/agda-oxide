{-# OPTIONS --safe --without-K #-}

module eval_natural_demand where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- Model the projection fragment. A checked operand may pass through
-- several calls before a consumer looks inside one of its fields.
data Field : Set where
  first second : Field

data Operand (A : Set) : Set where
  leaf : A → Operand A
  pair : Operand A → Operand A → Operand A
  forward : Operand A → Operand A

-- Constructor fields on the evaluation stack are newest first.
data Stack (A : Set) : Set where
  result : A → Stack A
  fields : Stack A → Stack A → Stack A

project : ∀ {A} → Stack A → List Field → Maybe A
project (result x) [] = just x
project (result _) (_ ∷ _) = nothing
project (fields _ _) [] = nothing
project (fields y x) (first ∷ path) = project x path
project (fields y x) (second ∷ path) = project y path

module Selection (Source Value : Set) (evaluate : Source → Value) where
  eager : Operand Source → Stack Value
  eager (leaf x) = result (evaluate x)
  eager (pair x y) = fields (eager y) (eager x)
  eager (forward x) = eager x

  demand : Operand Source → List Field → Maybe Value
  demand (leaf x) [] = just (evaluate x)
  demand (leaf _) (_ ∷ _) = nothing
  demand (pair _ _) [] = nothing
  demand (pair x y) (first ∷ path) = demand x path
  demand (pair x y) (second ∷ path) = demand y path
  demand (forward x) path = demand x path

  -- This includes invalid projections and preserves their failed result.
  agreement : ∀ x path → demand x path ≡ project (eager x) path
  agreement (leaf x) [] = refl
  agreement (leaf x) (_ ∷ _) = refl
  agreement (pair x y) [] = refl
  agreement (pair x y) (first ∷ path) = agreement x path
  agreement (pair x y) (second ∷ path) = agreement y path
  agreement (forward x) path = agreement x path
