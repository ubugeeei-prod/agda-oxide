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

-- Each window contains exactly n reached dispatches. An enclosing
-- specialization can bypass any number of would-be dispatches without
-- consuming a slot. A miss includes an unpaid guard or a resumed read.
module Residual where
  data Window : Nat → Set where
    empty : Window zero
    bypass : ∀ {n} → Window n → Window n
    miss hit : ∀ {n} → Window n → Window (suc n)

  hits : ∀ {n} → Window n → Nat
  hits empty = zero
  hits (bypass w) = hits w
  hits (miss w) = hits w
  hits (hit w) = suc (hits w)

  erase : ∀ {n} → Window n → Window n
  erase empty = empty
  erase (bypass w) = erase w
  erase (miss w) = miss (erase w)
  erase (hit w) = hit (erase w)

  residual-only : ∀ {n} (w : Window n) → hits (erase w) ≡ hits w
  residual-only empty = refl
  residual-only (bypass w) = residual-only w
  residual-only (miss w) = residual-only w
  residual-only (hit w) rewrite residual-only w = refl

  -- Use the last losing hit count as the cutoff. Pricing supplies it
  -- once per rule. Both complete windows must clear it.
  both : Bool → Bool → Bool
  both true b = b
  both false _ = false

  keep : ∀ {n} → Nat → Window (suc n) → Window (suc n) → Bool
  keep cutoff a b = both (beats (hits a) cutoff) (beats (hits b) cutoff)

  independent : ∀ {n} cutoff (a b : Window (suc n)) →
                keep cutoff (erase a) (erase b) ≡ keep cutoff a b
  independent cutoff a b rewrite residual-only a | residual-only b = refl

  -- Even a perfect first window cannot pay for vanished demand.
  second-loses : ∀ {n} cutoff (a b : Window (suc n)) →
                 beats (hits b) cutoff ≡ false → keep cutoff a b ≡ false
  second-loses cutoff a b loss with beats (hits a) cutoff
  ... | false = refl
  ... | true = loss

  -- Before local trials, charge each nonempty observation separately.
  -- Another restart cannot turn a rejected aggregate into an offer.
  charge-more : ∀ gain cost extra →
                beats gain cost ≡ false → beats gain (cost + extra) ≡ false
  charge-more zero cost extra loss = refl
  charge-more (suc gain) zero extra ()
  charge-more (suc gain) (suc cost) extra loss =
    charge-more gain cost extra loss

  -- The two projections include opposite prices for an incomplete
  -- final pair. For a fixed population and startup count, pricing gives
  -- one cutoff. Results between the projections cannot reverse agreement.
  -- There is no assumption that the true population lies between them.
  module Sample where
    try : ∀ {low n} cutoff → low ≤ n →
          beats low cutoff ≡ true → beats n cutoff ≡ true
    try cutoff z≤n ()
    try zero (s≤s _) _ = refl
    try (suc cutoff) (s≤s p) win = try cutoff p win

    withhold : ∀ {n high} cutoff → n ≤ high →
               beats high cutoff ≡ false → beats n cutoff ≡ false
    withhold cutoff z≤n _ = refl
    withhold zero (s≤s _) ()
    withhold (suc cutoff) (s≤s p) loss = withhold cutoff p loss

    -- Each element is the inclusive last reached slot. The same
    -- subtraction counts visits and nonempty phases, using phase maxima.
    module Shared where
      entries : List Nat → Nat
      entries [] = zero
      entries (_ ∷ xs) = suc (entries xs)

      omitted reached : Nat → List Nat → Nat
      omitted i [] = zero
      omitted i (x ∷ xs) with beats i x
      ... | true = suc (omitted i xs)
      ... | false = omitted i xs

      reached i [] = zero
      reached i (x ∷ xs) with beats i x
      ... | true = reached i xs
      ... | false = suc (reached i xs)

      shift : ∀ x y → suc (x + y) ≡ x + suc y
      shift zero y = refl
      shift (suc x) y rewrite shift x y = refl

      split : ∀ i xs → entries xs ≡ omitted i xs + reached i xs
      split i [] = refl
      split i (x ∷ xs) with beats i x
      ... | true rewrite split i xs = refl
      ... | false rewrite split i xs = shift (omitted i xs) (reached i xs)

      cancel : ∀ x y → (x + y) - x ≡ y
      cancel zero y = refl
      cancel (suc x) y = cancel x y

      recover : ∀ i xs → entries xs - omitted i xs ≡ reached i xs
      recover i xs rewrite split i xs = cancel (omitted i xs) (reached i xs)

      -- Extending a phase leaves a slot unvisited exactly when both
      -- the earlier maximum and the new dispatch fall short.
      absent : ∀ i x y → beats i (larger x y) ≡ both (beats i x) (beats i y)
      absent zero x y = refl
      absent (suc i) zero y = refl
      absent (suc i) (suc x) zero with beats i x
      ... | false = refl
      ... | true = refl
      absent (suc i) (suc x) (suc y) = absent i x y
