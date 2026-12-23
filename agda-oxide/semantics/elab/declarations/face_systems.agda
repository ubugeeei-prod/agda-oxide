{-# OPTIONS --safe --without-K #-}

module face_systems where

open import Agda.Builtin.Nat using (_==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A clause has common patterns, which a number stands for, and one face with
-- its body. A system has the common patterns and all of its faces.

record Clause (Face : Set) : Set where
  constructor _▹_
  field
    common : ℕ
    face : Face

record System (Face : Set) : Set where
  constructor system
  field
    common : ℕ
    first : Face
    others : List Face

module _ {Face : Set} where

  -- Put a clause in front of the systems made from the clauses after it. It
  -- joins the first of them when their common patterns are written alike.
  attach : Clause Face → List (System Face) → List (System Face)
  attach (common ▹ face) [] = system common face [] ∷ []
  attach (common ▹ face) (system other first others ∷ rest) with common == other
  ... | true = system common face (first ∷ others) ∷ rest
  ... | false = system common face [] ∷ system other first others ∷ rest

  join : List (Clause Face) → List (System Face)
  join [] = []
  join (clause ∷ clauses) = attach clause (join clauses)

  append : List Face → List Face → List Face
  append [] later = later
  append (face ∷ faces) later = face ∷ append faces later

  faces-of-systems : List (System Face) → List Face
  faces-of-systems [] = []
  faces-of-systems (system _ first others ∷ rest) =
    first ∷ append others (faces-of-systems rest)

  faces-of-clauses : List (Clause Face) → List Face
  faces-of-clauses [] = []
  faces-of-clauses ((_ ▹ face) ∷ clauses) = face ∷ faces-of-clauses clauses

  attach-keeps-faces : ∀ common face systems →
    faces-of-systems (attach (common ▹ face) systems)
      ≡ face ∷ faces-of-systems systems
  attach-keeps-faces common face [] = refl
  attach-keeps-faces common face (system other _ _ ∷ _) with common == other
  ... | true = refl
  ... | false = refl

  -- Joining neither loses nor reorders a face.
  join-keeps-faces : ∀ clauses →
    faces-of-systems (join clauses) ≡ faces-of-clauses clauses
  join-keeps-faces [] = refl
  join-keeps-faces ((common ▹ face) ∷ clauses)
    rewrite attach-keeps-faces common face (join clauses)
          | join-keeps-faces clauses = refl

-- Only neighbours join: an equal clause further away starts a new system.
_ : join ((0 ▹ true) ∷ (0 ▹ false) ∷ (1 ▹ true) ∷ (0 ▹ true) ∷ [])
      ≡ system 0 true (false ∷ []) ∷ system 1 true [] ∷ system 0 true [] ∷ []
_ = refl

-- Spelling, auxiliary declarations, and token ranges are covered by the
-- executable cases.
