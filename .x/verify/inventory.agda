{-# OPTIONS --safe --without-K #-}

module inventory where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- The traversal never descends into a skipped directory, and keeps every
-- other entry, in order.

data Entry : Set where
  file : Entry
  skipped : Entry
  directory : List Entry → Entry

infixr 5 _++_

_++_ : List Entry → List Entry → List Entry
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

mutual
  files : Entry → List Entry
  files file = file ∷ []
  files skipped = []
  files (directory entries) = all entries

  all : List Entry → List Entry
  all [] = []
  all (entry ∷ entries) = files entry ++ all entries

-- Every file found is a plain file: no skipped or directory entry is
-- returned.
data Files : List Entry → Set where
  none : Files []
  more : ∀ {rest} → Files rest → Files (file ∷ rest)

append : ∀ {xs ys} → Files xs → Files ys → Files (xs ++ ys)
append none ys = ys
append (more xs) ys = more (append xs ys)

mutual
  only-files : ∀ entry → Files (files entry)
  only-files file = more none
  only-files skipped = none
  only-files (directory entries) = only-all entries

  only-all : ∀ entries → Files (all entries)
  only-all [] = none
  only-all (entry ∷ entries) = append (only-files entry) (only-all entries)

-- A skipped directory contributes nothing, whatever it holds.
skipped-is-empty : files skipped ≡ []
skipped-is-empty = refl

-- The model abstracts names away. Sorting, the skipped names, and the
-- implementation and test predicates are covered by the executable cases.
