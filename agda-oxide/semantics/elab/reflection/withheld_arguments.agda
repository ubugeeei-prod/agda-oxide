{-# OPTIONS --safe --without-K #-}

module withheld_arguments where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- Applications whose arguments are values, and the shown ones whose
-- arguments are keys of a table of withheld values.
module _ {Head Value Key : Set}
  (withhold : Value → Key) (value : Key → Value)
  (kept : ∀ v → value (withhold v) ≡ v) where

  data Applied (Argument : Set) : Set where
    _applied-to_ : Head → List Argument → Applied Argument

  map : ∀ {A B : Set} → (A → B) → List A → List B
  map f [] = []
  map f (x ∷ xs) = f x ∷ map f xs

  show : Applied Value → Applied Key
  show (head applied-to arguments) = head applied-to map withhold arguments

  unquoted : Applied Key → Applied Value
  unquoted (head applied-to keys) = head applied-to map value keys

  restored : ∀ arguments → map value (map withhold arguments) ≡ arguments
  restored [] = refl
  restored (v ∷ arguments) rewrite kept v | restored arguments = refl

  -- Unquoting a shown application gives it back, whatever its arguments are.
  sound : ∀ application → unquoted (show application) ≡ application
  sound (head applied-to arguments) rewrite restored arguments = refl
