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

-- For a fixed parent and a valid store stamp, represent the set of
-- completed children by its membership function. Only a successful
-- comparison can add a child. The executable bounds this set to six bits.
module Siblings where
  open import Agda.Builtin.Bool using (Bool; false; true)
  open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)

  Mask : Set
  Mask = Nat → Bool

  add : Nat → Mask → Mask
  add i seen j with i == j
  ... | true = true
  ... | false = seen j

  same : ∀ i → (i == i) ≡ true
  same zero = refl
  same (suc i) = same i

  stored : ∀ i seen → add i seen i ≡ true
  stored i seen rewrite same i = refl

  distinct : ∀ i j seen → (i == j) ≡ false → add i seen j ≡ seen j
  distinct i j seen eq rewrite eq = refl

  retained : ∀ i j (seen : Mask) → seen j ≡ true → add i seen j ≡ true
  retained i j seen ok with i == j
  ... | true = refl
  ... | false = ok
