{-# OPTIONS --safe --without-K #-}

module split_inquiries where

open import Agda.Builtin.Equality using (_≡_; refl)

-- A lambda that splits one constructor and leaves the rest to a variable
-- is total, and each branch has the goal that the type of the lambda gives
-- at its pattern.
module Split (Fields Other : Set) where

  data Data : Set where
    chosen : Fields → Data
    others : Other → Data

  module _ (P : Data → Set)
    (branch : (x : Fields) → P (chosen x)) (rest : (d : Data) → P d) where

    lambda : (d : Data) → P d
    lambda (chosen x) = branch x
    lambda d@(others _) = rest d

    first-branch : ∀ x → lambda (chosen x) ≡ branch x
    first-branch x = refl

    fallback : ∀ y → lambda (others y) ≡ rest (others y)
    fallback y = refl

  -- With a goal that does not depend on the fields, the goal of the first
  -- branch is a type of the outer context.
  constant-goal : (A : Set) (x : Fields) → (λ (_ : Data) → A) (chosen x) ≡ A
  constant-goal A x = refl
