{-# OPTIONS --safe --without-K #-}

module reflection_primitives where

open import Agda.Builtin.Equality using (_≡_; refl)

data Name : Set where
  equality less show fixity words : Name

data Meta : Set where
  meta-equality meta-less show-meta meta-to-nat : Meta

data Primitive : Set where
  name : Name → Primitive
  meta : Meta → Primitive

data Behaviour : Set where
  computes neutral : Behaviour

behaviour : Primitive → Behaviour
behaviour (name _) = computes
behaviour (meta _) = neutral

data OnName : Primitive → Set where
  on-name : ∀ op → OnName (name op)

-- Every primitive that computes acts on a quoted name.
computes-on-names : ∀ operation →
  behaviour operation ≡ computes → OnName operation
computes-on-names (name op) _ = on-name op
computes-on-names (meta _) ()
