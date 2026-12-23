{-# OPTIONS --safe --without-K #-}

module copattern_goals where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

module _ {Term Type : Set} (projection : ℕ → Term) where

  -- The domains of a constructor's fields, each over the values before it.
  Signature : Set
  Signature = List (List Term → Type)

  -- The goal of the field [target], where [index] fields are passed.
  goal : ℕ → List Term → Signature → ℕ → Maybe Type
  goal index given [] target = nothing
  goal index given (domain ∷ signature) zero = just (domain given)
  goal index given (domain ∷ signature) (suc target) =
    goal (suc index) (projection index ∷ given) signature target

  -- The values that the earlier fields stand for, last first.
  earlier : ℕ → List Term → ℕ → List Term
  earlier index given zero = given
  earlier index given (suc count) =
    earlier (suc index) (projection index ∷ given) count

  domain-at : Signature → ℕ → Maybe (List Term → Type)
  domain-at [] _ = nothing
  domain-at (domain ∷ _) zero = just domain
  domain-at (_ ∷ signature) (suc target) = domain-at signature target

  -- A field's goal is its domain at the projections of the record that is
  -- being defined.
  correct : ∀ index given signature target {domain} →
    domain-at signature target ≡ just domain →
    goal index given signature target ≡ just (domain (earlier index given target))
  correct index given (domain ∷ signature) zero refl = refl
  correct index given (_ ∷ signature) (suc target) found =
    correct (suc index) (projection index ∷ given) signature target found
