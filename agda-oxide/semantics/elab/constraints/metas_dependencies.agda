{-# OPTIONS --safe --without-K #-}

module metas_dependencies where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

_∨_ : Bool → Bool → Bool
true ∨ _ = true
false ∨ y = y

-- A solution whose subtrees may be certified before they are read.
data Solution : Set where
  leaf : Bool → Solution
  both : Solution → Solution → Solution

-- The full query: whether a pending variable occurs.
pending : Solution → Bool
pending (leaf occurs) = occurs
pending (both x y) = pending x ∨ pending y

module Shortcut
  (certified : Solution → Bool)
  (sound : ∀ x → certified x ≡ true → pending x ≡ false)
  where

  visit : Solution → Bool
  visit x with certified x
  ... | true = false
  visit (leaf occurs) | false = occurs
  visit (both x y) | false = visit x ∨ visit y

  -- Skipping a certified subtree never changes the answer, so trying
  -- certificates on a few subtrees only affects the cost.
  agrees : ∀ x → visit x ≡ pending x
  agrees x with certified x in found
  agrees x | true rewrite sound x found = refl
  agrees (leaf occurs) | false = refl
  agrees (both x y) | false rewrite agrees x | agrees y = refl
