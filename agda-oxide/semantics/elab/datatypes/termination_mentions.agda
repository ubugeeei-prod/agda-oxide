{-# OPTIONS --safe --without-K #-}

module termination_mentions where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-assoc : ∀ {A : Set} (xs ys zs : List A) →
  (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs rewrite ++-assoc xs ys zs = refl

-- A clause whose solved metavariables hold further terms.
data Clause (Name : Set) : Set where
  definition : Name → Clause Name
  variable-term : Clause Name
  apply : Clause Name → Clause Name → Clause Name
  solved : Clause Name → Clause Name

module Scan {Name : Set} (in-group : Name → Bool) where
  keep : Name → List Name → List Name
  keep n found with in-group n
  ... | true = n ∷ found
  ... | false = found

  -- Substitute every solution and collect the members of the group.
  expand : Clause Name → List Name → List Name
  expand (definition n) found = keep n found
  expand variable-term found = found
  expand (apply f x) found = expand x (expand f found)
  expand (solved t) found = expand t found

  data Independent : Clause Name → Set where
    outside : ∀ {n} → in-group n ≡ false → Independent (definition n)
    plain : Independent variable-term
    both : ∀ {f x} → Independent f → Independent x → Independent (apply f x)
    solution : ∀ {t} → Independent t → Independent (solved t)

  -- A probe that proves a term independent of the group can skip its
  -- expansion: nothing would have been found.
  skip : ∀ {t} → Independent t → ∀ found → expand t found ≡ found
  skip (outside p) found rewrite p = refl
  skip plain found = refl
  skip (both {f} p q) found rewrite skip p found = skip q found
  skip (solution p) found = skip p found
