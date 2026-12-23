{-# OPTIONS --safe --without-K #-}

module indexed_pairs where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- What a split leaves of each component. The list ends where the tail of the
-- pair is unchanged.
data Component (A : Set) : Set where
  fixed : A → Component A
  free : Component A

-- The pairs whose components agree with the fixed ones.
data Refines {A : Set} : List (Component A) → List A → Set where
  tail : ∀ {values} → Refines [] values
  keep : ∀ {value shape values} →
         Refines shape values → Refines (fixed value ∷ shape) (value ∷ values)
  pass : ∀ {value shape values} →
         Refines shape values → Refines (free ∷ shape) (value ∷ values)

-- The arguments of the new metavariable: the free components, then the tail.
arguments : {A : Set} {shape : List (Component A)} {values : List A} →
            Refines shape values → List A
arguments (tail {values}) = values
arguments (keep rest) = arguments rest
arguments (pass {value} rest) = value ∷ arguments rest

rebuild : {A : Set} → List (Component A) → List A → List A
rebuild [] values = values
rebuild (fixed value ∷ shape) values = value ∷ rebuild shape values
rebuild (free ∷ shape) [] = []
rebuild (free ∷ shape) (value ∷ values) = value ∷ rebuild shape values

-- The arguments still determine every component, so a solution can use them.
complete : {A : Set} {shape : List (Component A)} {values : List A}
           (refines : Refines shape values) →
           rebuild shape (arguments refines) ≡ values
complete tail = refl
complete (keep {value} {shape} rest)
  with rebuild shape (arguments rest) | complete rest
... | _ | refl = refl
complete (pass {value} {shape} rest)
  with rebuild shape (arguments rest) | complete rest
... | _ | refl = refl
