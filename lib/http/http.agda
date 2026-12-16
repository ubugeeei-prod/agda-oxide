{-# OPTIONS --safe --without-K #-}

module http where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- A server-sent event carries its data as lines, one `data:` field each.
-- A reader joins the fields' lines with line breaks. This models `event`:
-- the data is split at every line break, no field contains one, and the
-- reader recovers exactly the data that was sent.

data Char : Set where
  newline : Char
  other : Nat → Char

infixr 5 _++_

_++_ : List Char → List Char → List Char
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- The first line and the lines after it.
lines : List Char → List Char × List (List Char)
lines [] = [] , []
lines (newline ∷ xs) = [] , (fst (lines xs) ∷ snd (lines xs))
lines (other c ∷ xs) = (other c ∷ fst (lines xs)) , snd (lines xs)

-- What a reader reassembles from the fields.
join : List Char → List (List Char) → List Char
join first [] = first
join first (next ∷ rest) = first ++ newline ∷ join next rest

join-cons : ∀ c first rest → join (c ∷ first) rest ≡ c ∷ join first rest
join-cons c first [] = refl
join-cons c first (next ∷ rest) = refl

round-trip : ∀ data' → join (fst (lines data')) (snd (lines data')) ≡ data'
round-trip [] = refl
round-trip (newline ∷ xs) = cong (newline ∷_) (round-trip xs)
round-trip (other c ∷ xs) =
  trans (join-cons (other c) (fst (lines xs)) (snd (lines xs)))
        (cong (other c ∷_) (round-trip xs))

-- No field contains a line break.
data Clean : List Char → Set where
  [] : Clean []
  _∷_ : ∀ {c cs} → Clean cs → Clean (other c ∷ cs)

data All-clean : List (List Char) → Set where
  [] : All-clean []
  _∷_ : ∀ {l ls} → Clean l → All-clean ls → All-clean (l ∷ ls)

first-clean : ∀ data' → Clean (fst (lines data'))
rest-clean : ∀ data' → All-clean (snd (lines data'))

first-clean [] = []
first-clean (newline ∷ xs) = []
first-clean (other c ∷ xs) = _∷_ (first-clean xs)

rest-clean [] = []
rest-clean (newline ∷ xs) = first-clean xs ∷ rest-clean xs
rest-clean (other c ∷ xs) = rest-clean xs
