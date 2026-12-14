{-# OPTIONS --safe --without-K #-}

module workspace_audit where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- The naming audit reports the first path with a problem, in inventory
-- order, and passes only when no path has one.

data Path : Set where
  aligned misplaced-snapshot unaligned : Path

data Problem : Set where
  snapshot-outside name : Problem

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A

problem : Path → Maybe Problem
problem aligned = nothing
problem misplaced-snapshot = just snapshot-outside
problem unaligned = just name

first : List Path → Maybe Problem
first [] = nothing
first (path ∷ paths) with problem path
... | nothing = first paths
... | just found = just found

data All-aligned : List Path → Set where
  none : All-aligned []
  more : ∀ {paths} → All-aligned paths → All-aligned (aligned ∷ paths)

-- An inventory of aligned paths passes ...
aligned-passes : ∀ {paths} → All-aligned paths → first paths ≡ nothing
aligned-passes none = refl
aligned-passes (more rest) = aligned-passes rest

-- ... and a problem stops the audit at that path.
stops-at : ∀ paths → first (unaligned ∷ paths) ≡ just name
stops-at paths = refl

-- The model abstracts each path to its classification. The name rules,
-- the Dune and Cargo reports, and the file traversal are covered by the
-- executable cases.
