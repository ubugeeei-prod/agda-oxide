{-# OPTIONS --safe --without-K #-}

module admission where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)

-- Offers have already paid their individual costs. A batch must beat
-- the remaining fixed cost strictly, including on the very last site.
beats : Nat → Nat → Bool
beats zero _ = false
beats (suc gain) zero = true
beats (suc gain) (suc cost) = beats gain cost

total : List Nat → Nat
total [] = zero
total (x ∷ xs) = x + total xs

-- Consume an offer without summing all savings. Stop as soon as an
-- offer exceeds the remaining charge. A tie still needs another offer.
pay : Nat → Nat → (Nat → Bool) → Bool
pay zero cost next = next cost
pay (suc x) zero next = true
pay (suc x) (suc cost) next = pay x cost next

admit : List Nat → Nat → Bool
admit [] cost = false
admit (x ∷ xs) cost = pay x cost (admit xs)

step : ∀ x cost (xs : List Nat) →
       (∀ c → admit xs c ≡ beats (total xs) c) →
       pay x cost (admit xs) ≡ beats (x + total xs) cost
step zero cost xs ih = ih cost
step (suc x) zero xs ih = refl
step (suc x) (suc cost) xs ih = step x cost xs ih

-- This specifies the fixed-cost test for any selected subset. It does
-- not model profile prediction, ranking, or machine integer bounds.
covers : ∀ xs cost → admit xs cost ≡ beats (total xs) cost
covers [] cost = refl
covers (x ∷ xs) cost = step x cost xs (covers xs)

-- A body has positive width and a net gain after its own setup. The
-- candidate list starts with the latest input. The optimum for a budget
-- either skips it or reserves its entire width and uses the suffix once.
data Body : Set where
  body : (extraWidth gain : Nat) → Body

data Feasible : List Body → Nat → Nat → Set where
  empty : ∀ {b} → Feasible [] b zero
  skip : ∀ {x xs b g} → Feasible xs b g → Feasible (x ∷ xs) b g
  take : ∀ {w v xs b g} → beats (suc w) b ≡ false →
         Feasible xs (b - suc w) g → Feasible (body w v ∷ xs) b (v + g)

larger : Nat → Nat → Nat
larger zero y = y
larger (suc x) zero = suc x
larger (suc x) (suc y) = suc (larger x y)

best : List Body → Nat → Nat
best [] b = zero
best (body w v ∷ xs) b with beats (suc w) b
... | true = best xs b
... | false = larger (best xs b) (v + best xs (b - suc w))

choose : ∀ (P : Nat → Set) x y → P x → P y → P (larger x y)
choose P zero y p q = q
choose P (suc x) zero p q = p
choose P (suc x) (suc y) p q = choose (λ n → P (suc n)) x y p q

attained : ∀ xs b → Feasible xs b (best xs b)
attained [] b = empty
attained (body w v ∷ xs) b with beats (suc w) b in fit
... | true = skip (attained xs b)
... | false =
  choose (Feasible (body w v ∷ xs) b) (best xs b) (v + best xs (b - suc w))
    (skip (attained xs b)) (take fit (attained xs (b - suc w)))

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

left : ∀ {g x} y → g ≤ x → g ≤ larger x y
left y z≤n = z≤n
left zero (s≤s p) = s≤s p
left (suc y) (s≤s p) = s≤s (left y p)

right : ∀ {g y} x → g ≤ y → g ≤ larger x y
right x z≤n = z≤n
right zero (s≤s p) = s≤s p
right (suc x) (s≤s p) = s≤s (right x p)

plus : ∀ {g h} v → g ≤ h → v + g ≤ v + h
plus zero p = p
plus (suc v) p = s≤s (plus v p)

optimal : ∀ {xs b g} → Feasible xs b g → g ≤ best xs b
optimal empty = z≤n
optimal (skip {body w v} {xs} {b} p) with beats (suc w) b
... | true = optimal p
... | false = left (v + best xs (b - suc w)) (optimal p)
optimal (take {w} {v} {xs} {b} fit p) rewrite fit =
  right (best xs b) (plus v (optimal p))

-- The shared fee is only tested against the best feasible total.
profitable : List Body → Nat → Nat → Bool
profitable xs b fixed = beats (best xs b) fixed

joint : profitable (body 4 6 ∷ body 2 5 ∷ []) 8 10 ≡ true
joint = refl

too-small : profitable (body 4 6 ∷ body 2 5 ∷ []) 7 10 ≡ false
too-small = refl
