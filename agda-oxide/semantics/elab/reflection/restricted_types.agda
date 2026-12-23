{-# OPTIONS --safe --without-K #-}

module restricted_types where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

module _ {Value Sort : Set} where

  -- The type of a family: a sort over the values of its arguments.
  data Family : Set where
    sort : Sort → Family
    pi : (Value → Family) → Family

  data Applies : Family → List Value → Sort → Set where
    done : ∀ {result} → Applies (sort result) [] result
    argument : ∀ {body value rest result} →
      Applies (body value) rest result → Applies (pi body) (value ∷ rest) result

  -- The sort at the written arguments, or the given one if the family does
  -- not end in a sort there.
  applied : Family → List Value → Sort → Sort
  applied (sort result) [] fallback = result
  applied (sort _) (_ ∷ _) fallback = fallback
  applied (pi _) [] fallback = fallback
  applied (pi body) (value ∷ rest) fallback = applied (body value) rest fallback

  -- A family with all its arguments never needs the fallback.
  exact : ∀ {family values result} fallback →
    Applies family values result → applied family values fallback ≡ result
  exact fallback done = refl
  exact fallback (argument applies) = exact fallback applies
