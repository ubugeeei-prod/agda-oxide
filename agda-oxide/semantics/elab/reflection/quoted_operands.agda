{-# OPTIONS --safe --without-K #-}

module quoted_operands where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- Splitting the operands of a macro application at the binders of the
-- macro. A hidden binder that no operand names is skipped, and an operand
-- that fits no binder ends the arguments of the macro.
module Split (Binder Operand : Set) where

  data Fit : Set where
    fits skipped ends : Fit

  record Parts : Set where
    constructor parts
    field
      arguments rest : List Operand

  add : Operand → Parts → Parts
  add x (parts arguments rest) = parts (x ∷ arguments) rest

  module _ (fit : Binder → Operand → Fit) where

    split : List Binder → List Operand → Parts
    split [] xs = parts [] xs
    split (b ∷ bs) [] = parts [] []
    split (b ∷ bs) (x ∷ xs) with fit b x
    ... | fits = add x (split bs xs)
    ... | skipped = split bs (x ∷ xs)
    ... | ends = parts [] (x ∷ xs)

    _++_ : List Operand → List Operand → List Operand
    [] ++ ys = ys
    (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

    cong-∷ : ∀ x {xs ys : List Operand} → xs ≡ ys → x ∷ xs ≡ x ∷ ys
    cong-∷ x refl = refl

    -- Every written operand is used once and in order, either by the macro
    -- or by the term that it produces.
    keeps-operands : ∀ bs xs →
      Parts.arguments (split bs xs) ++ Parts.rest (split bs xs) ≡ xs
    keeps-operands [] xs = refl
    keeps-operands (b ∷ bs) [] = refl
    keeps-operands (b ∷ bs) (x ∷ xs) with fit b x
    ... | fits = cong-∷ x (keeps-operands bs xs)
    ... | skipped = keeps-operands bs (x ∷ xs)
    ... | ends = refl
