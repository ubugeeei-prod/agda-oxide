{-# OPTIONS --safe --without-K #-}

module clause_items where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

private
  variable
    A : Set

infixr 5 _++_

_++_ : List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- An item is a sequence of atoms. Every atom is an arrow or is not.
data Atom (A : Set) : Set where
  arrow : Atom A
  other : A → Atom A

data Free {A : Set} : List (Atom A) → Set where
  [] : Free []
  _∷_ : ∀ x {rest} → Free rest → Free (other x ∷ rest)

data Split {A : Set} (atoms : List (Atom A)) : Set where
  plain : Free atoms → Split atoms
  inversion : ∀ before after → Free before → atoms ≡ before ++ (arrow ∷ after) →
              Split atoms

-- An item with an arrow is split at the first one, and no atom is lost.
split : (atoms : List (Atom A)) → Split atoms
split [] = plain []
split (arrow ∷ rest) = inversion [] rest [] refl
split (other x ∷ rest) with split rest
... | plain free = plain (x ∷ free)
... | inversion before after free refl =
  inversion (other x ∷ before) after (x ∷ free) refl

-- Inline items come before ordinary ones.
data Kind : Set where
  inline ordinary : Kind

data Ordinary : List Kind → Set where
  [] : Ordinary []
  next : ∀ {rest} → Ordinary rest → Ordinary (ordinary ∷ rest)

data Ordered : List Kind → Set where
  tail : ∀ {rest} → Ordinary rest → Ordered rest
  next : ∀ {rest} → Ordered rest → Ordered (inline ∷ rest)

-- The flag records whether an ordinary item was read.
accepts : Bool → List Kind → Bool
accepts seen [] = true
accepts seen (ordinary ∷ rest) = accepts true rest
accepts true (inline ∷ rest) = false
accepts false (inline ∷ rest) = accepts false rest

accepted-ordinary : ∀ kinds → accepts true kinds ≡ true → Ordinary kinds
accepted-ordinary [] eq = []
accepted-ordinary (ordinary ∷ rest) eq = next (accepted-ordinary rest eq)
accepted-ordinary (inline ∷ rest) ()

accepted : ∀ kinds → accepts false kinds ≡ true → Ordered kinds
accepted [] eq = tail []
accepted (ordinary ∷ rest) eq = tail (next (accepted-ordinary rest eq))
accepted (inline ∷ rest) eq = next (accepted rest eq)
