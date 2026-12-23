{-# OPTIONS --safe --without-K #-}

module metas_erasure_visits where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- A scope lists its local slots, the latest first. A visit marks the
-- slots it read, and depends on a scope only through those.
data Reads (Slot : Set) : List Bool → List Slot → List Slot → Set where
  done : ∀ {xs ys} → Reads Slot [] xs ys
  same : ∀ {marks x xs ys} → Reads Slot marks xs ys →
         Reads Slot (true ∷ marks) (x ∷ xs) (x ∷ ys)
  skip : ∀ {marks x y xs ys} → Reads Slot marks xs ys →
         Reads Slot (false ∷ marks) (x ∷ xs) (y ∷ ys)

select : ∀ {Slot : Set} → List Bool → List Slot → List Slot
select [] _ = []
select (_ ∷ _) [] = []
select (true ∷ marks) (x ∷ xs) = x ∷ select marks xs
select (false ∷ marks) (_ ∷ xs) = select marks xs

-- Scopes that agree at every slot read supply the same observations, so a
-- completed visit can stand for the other one.
reuse : ∀ {Slot : Set} {marks} {xs ys : List Slot} →
        Reads Slot marks xs ys → select marks xs ≡ select marks ys
reuse done = refl
reuse (same agree) rewrite reuse agree = refl
reuse (skip agree) = reuse agree
