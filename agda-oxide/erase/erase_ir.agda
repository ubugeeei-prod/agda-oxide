{-# OPTIONS --safe --without-K #-}

module erase_ir where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _==_)

------------------------------------------------------------------------
-- Erasing arguments preserves results

-- A definition's checked type telescope gives a mask: true marks an
-- argument that is a type, a level, or erased or irrelevant. The lowered
-- definition takes only the other arguments, and every call passes only
-- them. A body reads its arguments by position, as a case tree reads its
-- environment. Code below shows that when the body reads only retained
-- positions, renumbering those reads into the retained list computes the
-- same value. Keeping an argument is always allowed: an all-false mask
-- keeps every position. Lambda lifting is the same renumbering: the
-- lifted definition's parameters keep the captured positions of the
-- enclosing environment and the bound one, so a body that reads only those
-- computes the same value.

Mask : Set
Mask = List Bool

keep : {A : Set} → Mask → List A → List A
keep [] xs = xs
keep (_ ∷ _) [] = []
keep (true ∷ m) (_ ∷ xs) = keep m xs
keep (false ∷ m) (x ∷ xs) = x ∷ keep m xs

lookup : List Nat → Nat → Nat
lookup [] _ = 0
lookup (x ∷ _) zero = x
lookup (_ ∷ xs) (suc i) = lookup xs i

erased-at : Mask → Nat → Bool
erased-at [] _ = false
erased-at (e ∷ _) zero = e
erased-at (_ ∷ m) (suc i) = erased-at m i

-- The position of argument i among the retained ones.
position : Mask → Nat → Nat
position [] i = i
position (_ ∷ _) zero = zero
position (true ∷ m) (suc i) = position m i
position (false ∷ m) (suc i) = suc (position m i)

data Expr : Set where
  arg : Nat → Expr
  lit : Nat → Expr
  add : Expr → Expr → Expr
  ifz : Expr → Expr → Expr → Expr

eval : List Nat → Expr → Nat
eval xs (arg i) = lookup xs i
eval xs (lit n) = n
eval xs (add a b) = eval xs a + eval xs b
eval xs (ifz c z s) with eval xs c
... | zero = eval xs z
... | suc _ = eval xs s

rename : Mask → Expr → Expr
rename m (arg i) = arg (position m i)
rename m (lit n) = lit n
rename m (add a b) = add (rename m a) (rename m b)
rename m (ifz c z s) = ifz (rename m c) (rename m z) (rename m s)
