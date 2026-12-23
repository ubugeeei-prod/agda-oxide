{-# OPTIONS --safe --without-K #-}

module file_headers where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- The root's name is the written one, or the one that its path gives.
root-name : {Name : Set} → Maybe Name → Name → Name
root-name (just written) inferred = written
root-name nothing inferred = inferred

-- A written name does not depend on where the file is,
independent-of-path : {Name : Set} (written first second : Name) →
  root-name (just written) first ≡ root-name (just written) second
independent-of-path written first second = refl

-- and a file without one is named by its path alone.
named-by-path : {Name : Set} (inferred : Name) →
  root-name nothing inferred ≡ inferred
named-by-path inferred = refl
