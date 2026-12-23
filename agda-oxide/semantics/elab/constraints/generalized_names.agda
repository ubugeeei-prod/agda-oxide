{-# OPTIONS --safe --without-K #-}

module generalized_names where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)

-- A signature mentions names, and a binder hides its own in its body.
data Expr : Set where
  name : ℕ → Expr
  app : Expr → Expr → Expr
  bind : ℕ → Expr → Expr → Expr

member : ℕ → List ℕ → Bool
member n [] = false
member n (m ∷ ms) with n == m
... | true = true
... | false = member n ms

add : Bool → Bool → ℕ → List ℕ → List ℕ
add true _ n found = found
add false true n found = found
add false false n found = n ∷ found

-- Each variable is kept once, at its first use.
mentioned : List ℕ → Expr → List ℕ → List ℕ
mentioned bound (name n) found = add (member n bound) (member n found) n found
mentioned bound (app s t) found = mentioned bound t (mentioned bound s found)
mentioned bound (bind n type body) found =
  mentioned (n ∷ bound) body (mentioned bound type found)

data Extends (found : List ℕ) : List ℕ → Set where
  same : Extends found found
  more : ∀ {n ns} → Extends found ns → Extends found (n ∷ ns)

trans : ∀ {xs ys zs} → Extends xs ys → Extends ys zs → Extends xs zs
trans p same = p
trans p (more q) = more (trans p q)

add-extends : ∀ hidden known n found → Extends found (add hidden known n found)
add-extends true known n found = same
add-extends false true n found = same
add-extends false false n found = more same

-- What was found before stays, in its order.
extends : ∀ bound t found → Extends found (mentioned bound t found)
extends bound (name n) found =
  add-extends (member n bound) (member n found) n found
extends bound (app s t) found =
  trans (extends bound s found) (extends bound t (mentioned bound s found))
extends bound (bind n type body) found =
  trans (extends bound type found)
    (extends (n ∷ bound) body (mentioned bound type found))

-- The binder's type stands outside its scope, its body inside.
outside : mentioned [] (bind 1 (name 1) (app (name 1) (name 2))) [] ≡ 2 ∷ 1 ∷ []
outside = refl

hidden : mentioned [] (bind 1 (name 0) (name 1)) [] ≡ 0 ∷ []
hidden = refl
