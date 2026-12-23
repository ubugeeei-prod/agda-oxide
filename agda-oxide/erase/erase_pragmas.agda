{-# OPTIONS --safe --without-K #-}

module erase_pragmas where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

data Symbol : Set where
  blank equals other : Symbol

is-blank : Symbol → Bool
is-blank blank = true
is-blank equals = false
is-blank other = false

_++_ : List Symbol → List Symbol → List Symbol
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- A pragma's first word stops at the first blank and nowhere else, so an
-- operator such as [_>>=_] keeps its equals sign.
first-word : List Symbol → Σ (List Symbol) (λ _ → List Symbol)
continue : Bool → Symbol → List Symbol → Σ (List Symbol) (λ _ → List Symbol)

first-word [] = [] , []
first-word (x ∷ xs) = continue (is-blank x) x xs

continue true x xs = [] , (x ∷ xs)
continue false x xs = (x ∷ fst (first-word xs)) , snd (first-word xs)

-- The word and the rest make up the text.
whole : ∀ text → fst (first-word text) ++ snd (first-word text) ≡ text
whole [] = refl
whole (blank ∷ xs) = refl
whole (equals ∷ xs) rewrite whole xs = refl
whole (other ∷ xs) rewrite whole xs = refl

operator : fst (first-word (other ∷ equals ∷ other ∷ blank ∷ equals ∷ []))
         ≡ other ∷ equals ∷ other ∷ []
operator = refl
