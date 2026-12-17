{-# OPTIONS --safe --without-K #-}

module unify_rigid_patterns where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Each node represents one rigid, rule-free head along a unary spine.
-- Either open tail can be instantiated independently.
data Spine : Set where
  hole : Spine
  node : Nat → Spine → Spine

fill : Spine → Spine → Spine
fill hole tail = tail
fill (node h xs) tail = node h (fill xs tail)

data Empty : Set where

data Clash : Spine → Spine → Set where
  different : ∀ {h k xs ys} → (h ≡ k → Empty) →
              Clash (node h xs) (node k ys)
  below : ∀ {h xs ys} → Clash xs ys → Clash (node h xs) (node h ys)

disjoint : ∀ {xs ys} → Clash xs ys → ∀ left right →
           fill xs left ≡ fill ys right → Empty
disjoint (different unequal) left right eq = unequal (heads eq)
  where
  heads : ∀ {h k xs ys} → node h xs ≡ node k ys → h ≡ k
  heads refl = refl
disjoint (below conflict) left right eq =
  disjoint conflict left right (tails eq)
  where
  tails : ∀ {h k xs ys} → node h xs ≡ node k ys → xs ≡ ys
  tails refl = refl
