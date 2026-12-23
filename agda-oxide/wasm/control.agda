{-# OPTIONS --safe --without-K #-}

module control where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- What an instruction does to the nesting of blocks.
data Step : Set where
  opens closes stays : Step

_++_ : List Step → List Step → List Step
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

infixr 5 _++_

-- The depth after some steps, unless one closes a block that is not open.
depth : Nat → List Step → Maybe Nat
depth n [] = just n
depth n (opens ∷ xs) = depth (suc n) xs
depth zero (closes ∷ xs) = nothing
depth (suc n) (closes ∷ xs) = depth n xs
depth n (stays ∷ xs) = depth n xs

-- Balanced code can stand before any other code without changing its depth.
Balanced : List Step → Set
Balanced xs = ∀ n ys → depth n (xs ++ ys) ≡ depth n ys

assoc : ∀ xs ys zs → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
assoc [] ys zs = refl
assoc (x ∷ xs) ys zs rewrite assoc xs ys zs = refl

sequence : ∀ {xs ys} → Balanced xs → Balanced ys → Balanced (xs ++ ys)
sequence {xs} {ys} first second n zs
  rewrite assoc xs ys zs | first n (ys ++ zs) = second n zs

-- `when_` and `repeat_while`, whose branches leave the depth unchanged.
enclose : ∀ {body} → Balanced body → Balanced (opens ∷ body ++ closes ∷ [])
enclose {body} balanced n ys
  rewrite assoc body (closes ∷ []) ys = balanced (suc n) (closes ∷ ys)

-- `if_else`: the `else` between the arms neither opens nor closes.
if-else : ∀ {yes no} → Balanced yes → Balanced no →
  Balanced (opens ∷ (yes ++ stays ∷ no) ++ closes ∷ [])
if-else {yes} {no} left right =
  enclose {yes ++ stays ∷ no} (sequence {yes} {stays ∷ no} left right)

-- `endless`, and so `until`: a loop inside the block that `br 1` leaves.
endless : ∀ {body} → Balanced body →
  Balanced (opens ∷ (opens ∷ body ++ closes ∷ []) ++ closes ∷ [])
endless {body} balanced =
  enclose {opens ∷ body ++ closes ∷ []} (enclose {body} balanced)
