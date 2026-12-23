{-# OPTIONS --safe --without-K #-}

module openings where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

private
  variable
    A : Set

-- What follows the module name of an import.
data Atom (A : Set) : Set where
  as : Atom A
  other : A → Atom A

record Import (A : Set) : Set where
  constructor import-of
  field
    arguments : List (Atom A)
    alias : Maybe (Atom A)

-- The atoms are read newest first, so the final pair comes at the front.
split : List (Atom A) → Import A
split (target ∷ as ∷ reversed) = import-of reversed (just target)
split reversed = import-of reversed nothing

restore : Import A → List (Atom A)
restore (import-of reversed (just target)) = target ∷ as ∷ reversed
restore (import-of reversed nothing) = reversed

-- An alias clause takes exactly the final pair. Every other atom, an earlier
-- [as] included, stays an argument in its place.
lossless : (reversed : List (Atom A)) → restore (split reversed) ≡ reversed
lossless [] = refl
lossless (target ∷ []) = refl
lossless (target ∷ as ∷ reversed) = refl
lossless (target ∷ other _ ∷ reversed) = refl

trailing-as : (x : A) → split (as ∷ other x ∷ []) ≡ import-of (as ∷ other x ∷ []) nothing
trailing-as x = refl

second-as : (x : A) → split (other x ∷ as ∷ as ∷ []) ≡ import-of (as ∷ []) (just (other x))
second-as x = refl
