{-# OPTIONS --safe --without-K #-}

module metas_checked_fields where

open import Agda.Builtin.Equality using (_≡_; refl)

-- A parent keeps one witness: a completed child, or both of its first two
-- children.
data Child : Set where
  first second : Child

data Witness : Set where
  none all : Witness
  only : Child → Witness

data Covers : Witness → Child → Set where
  exactly : ∀ {c} → Covers (only c) c
  pair : ∀ {c} → Covers all c

-- Completing the sibling of a recorded child records the pair.
complete : Witness → Child → Witness
complete all _ = all
complete none c = only c
complete (only first) first = only first
complete (only first) second = all
complete (only second) first = all
complete (only second) second = only second

completed : ∀ w c → Covers (complete w c) c
completed all c = pair
completed none c = exactly
completed (only first) first = exactly
completed (only first) second = pair
completed (only second) first = pair
completed (only second) second = exactly

-- Neither child evicts the other on the next traversal.
kept : ∀ w c {d} → Covers w d → Covers (complete w c) d
kept all c pair = pair
kept (only first) first exactly = exactly
kept (only first) second exactly = pair
kept (only second) first exactly = pair
kept (only second) second exactly = exactly

settled : ∀ c → complete all c ≡ all
settled c = refl
