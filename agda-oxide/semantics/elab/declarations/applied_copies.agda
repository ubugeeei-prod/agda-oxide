{-# OPTIONS --safe --without-K #-}

module applied_copies where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.List using (List; []; _∷_)

module Parameter {A : Set} (x : A) where
  value : A
  value = x

-- Applying a module in an abstract block still exposes the original
-- computation rule for a transparent member.
module Forward {A : Set} (x : A) where
  abstract
    module Copy = Parameter x
    secret : A
    secret = x

  forwarded : Copy.value ≡ x
  forwarded = refl

-- A scope looks for the requested global among its own names first.
-- If none matches, consult its submodules in order.
module Lookup (Entity : Set) where
  first : List (Maybe Entity) → Maybe Entity
  first [] = nothing
  first (nothing ∷ rest) = first rest
  first (just found ∷ _) = just found

  member : List (Maybe Entity) → List (Maybe Entity) → Maybe Entity
  member names children with first names
  ... | just found = just found
  ... | nothing = first children

  local-precedence : ∀ names children value →
    first names ≡ just value → member names children ≡ just value
  local-precedence names children value eq rewrite eq = refl

  nested-fallback : ∀ names children →
    first names ≡ nothing → member names children ≡ first children
  nested-fallback names children eq rewrite eq = refl
