{-# OPTIONS --safe --without-K #-}

module term_values where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)

-- Fixity changes preserve the global identifier. A copy is ordered at
-- the global count recorded when it was introduced.
data Name : Set where
  defined refixed : Nat → Name
  copied : (target stamp boundary : Nat) → Name

target : Name → Nat
target (defined i) = i
target (refixed i) = i
target (copied i _ _) = i

earlier : Name → Name → Bool
earlier (copied _ i _) (copied _ j _) = i < j
earlier n (copied _ _ boundary) = target n < boundary
earlier (copied _ _ boundary) n with target n < boundary
... | true = false
... | false = true
earlier n m = target n < target m

refix-preserves-order : ∀ i n → earlier (defined i) n ≡ earlier (refixed i) n
refix-preserves-order i (defined _) = refl
refix-preserves-order i (refixed _) = refl
refix-preserves-order i (copied _ _ _) = refl

copy-order : ∀ a b i j left right →
  earlier (copied a i left) (copied b j right) ≡ (i < j)
copy-order a b i j left right = refl
