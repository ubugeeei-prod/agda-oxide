{-# OPTIONS --safe --without-K #-}

module instances_resolution where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

length : {A : Set} → List A → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)

drop : {A : Set} → ℕ → List A → List A
drop zero xs = xs
drop (suc n) [] = []
drop (suc n) (_ ∷ xs) = drop n xs

infixr 5 _++_
_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- Contexts grow at the front. Dropping the binders that the inner goal has
-- in addition gives the context of a goal that encloses it.
encloses : {A : Set} (inner outer : List A) →
           drop (length inner) (inner ++ outer) ≡ outer
encloses [] outer = refl
encloses (_ ∷ inner) outer = encloses inner outer

-- Every goal encloses itself.
itself : {A : Set} (context : List A) → drop zero context ≡ context
itself context = refl
