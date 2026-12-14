module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Greedy algorithms commit to the locally best choice and never revisit
-- it. They are correct only when the problem has the right structure, so
-- each needs its own proof.
--
--   1. Change-making: always take the largest coin that fits. For the coin
--      system {1, 2, 5} this is proved feasible (the coins add up to the
--      amount) and optimal (no list of coins with the same total is
--      shorter). The proof covers this coin system only; greedy fails for
--      others, as the end of part 1 shows.
--   2. Interval scheduling: from intervals sorted by finishing time, keep
--      each one that starts after the last kept one finishes. The result is
--      proved compatible, and no compatible selection is larger, by the
--      classic exchange argument.

------------------------------------------------------------------------
-- Part 1. Change-making

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

infix 4 _≤_

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

data Coin : Set where
  one two five : Coin

value : Coin → Nat
value one  = 1
value two  = 2
value five = 5

total : List Coin → Nat
total []       = 0
total (c ∷ cs) = value c + total cs

length : List Coin → Nat
length []       = 0
length (_ ∷ cs) = suc (length cs)

-- The greedy choice, by structural recursion in steps of five.
change : Nat → List Coin
change (suc (suc (suc (suc (suc n))))) = five ∷ change n
change 4 = two ∷ two ∷ []
change 3 = two ∷ one ∷ []
change 2 = two ∷ []
change 1 = one ∷ []
change 0 = []

-- Feasibility: the coins pay exactly the amount.
feasible : ∀ n → total (change n) ≡ n
feasible (suc (suc (suc (suc (suc n))))) rewrite feasible n = refl
feasible 4 = refl
feasible 3 = refl
feasible 2 = refl
feasible 1 = refl
feasible 0 = refl

count : Nat → Nat
count n = length (change n)

-- Key lemma: paying one more coin costs the greedy method at most one
-- more coin. Each case is a finite check followed by a step of five.
add-one : ∀ n → count (1 + n) ≤ suc (count n)
add-one (suc (suc (suc (suc (suc n))))) = s≤s (add-one n)
add-one 4 = s≤s z≤n
add-one 3 = s≤s (s≤s z≤n)
add-one 2 = ≤-refl
add-one 1 = s≤s z≤n
add-one 0 = ≤-refl

add-two : ∀ n → count (2 + n) ≤ suc (count n)
add-two (suc (suc (suc (suc (suc n))))) = s≤s (add-two n)
add-two 4 = s≤s (s≤s z≤n)
add-two 3 = s≤s z≤n
add-two 2 = ≤-refl
add-two 1 = ≤-refl
add-two 0 = ≤-refl

add-coin : ∀ c n → count (value c + n) ≤ suc (count n)
add-coin one  n = add-one n
add-coin two  n = add-two n
add-coin five n = ≤-refl

-- Optimality: any way of paying an amount uses at least as many coins as
-- the greedy way. Induction on the competing list, one coin at a time.
optimal : ∀ cs → count (total cs) ≤ length cs
optimal []       = z≤n
optimal (c ∷ cs) = ≤-trans (add-coin c (total cs)) (s≤s (optimal cs))

-- Greedy is not optimal for every coin system. With coins {1, 3, 4},
-- greedy pays 6 as 4 + 1 + 1 although 3 + 3 uses two coins.
greedy-134 : Nat → List Nat
greedy-134 (suc (suc (suc (suc n)))) = 4 ∷ greedy-134 n
greedy-134 3 = 3 ∷ []
greedy-134 2 = 1 ∷ 1 ∷ []
greedy-134 1 = 1 ∷ []
greedy-134 0 = []

not-optimal : greedy-134 6 ≡ 4 ∷ 1 ∷ 1 ∷ []
not-optimal = refl

example : change 18 ≡ five ∷ five ∷ five ∷ two ∷ one ∷ []
example = refl

------------------------------------------------------------------------
-- Part 2. Interval scheduling

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data Dec (A : Set) : Set where
  yes : A → Dec A
  no  : ¬ A → Dec A

_≤?_ : ∀ m n → Dec (m ≤ n)
zero  ≤? n     = yes z≤n
suc m ≤? zero  = no (λ ())
suc m ≤? suc n with m ≤? n
... | yes p = yes (s≤s p)
... | no ¬p = no (λ { (s≤s p) → ¬p p })

-- An interval occupies [start, finish).
record Interval : Set where
  constructor [_,_⟩
  field
    start finish : Nat
open Interval using (start; finish)

data All (P : Interval → Set) : List Interval → Set where
  []  : All P []
  _∷_ : ∀ {i is} → P i → All P is → All P (i ∷ is)

-- The input is sorted by finishing time.
data ByFinish : List Interval → Set where
  []  : ByFinish []
  _∷_ : ∀ {i is} → All (λ j → finish i ≤ finish j) is → ByFinish is → ByFinish (i ∷ is)

-- A selection keeps some of the intervals, in order.
infix 4 _⊑_
data _⊑_ : List Interval → List Interval → Set where
  done : ∀ {is} → [] ⊑ is
  skip : ∀ {js is i} → js ⊑ is → js ⊑ i ∷ is
  keep : ∀ {js is i} → js ⊑ is → i ∷ js ⊑ i ∷ is

-- Compatible from b: each interval starts after the previous one, or the
-- time b, has finished.
data Compatible (b : Nat) : List Interval → Set where
  []  : Compatible b []
  _∷_ : ∀ {i is} → b ≤ start i → Compatible (finish i) is → Compatible b (i ∷ is)

intervals : List Interval → Nat
intervals []       = 0
intervals (_ ∷ is) = suc (intervals is)

-- Keep each interval that starts no earlier than the last kept one ends.
schedule : Nat → List Interval → List Interval
schedule b []       = []
schedule b (i ∷ is) with b ≤? start i
... | yes _ = i ∷ schedule (finish i) is
... | no  _ = schedule b is

-- Feasibility: the schedule is a compatible selection of the input.
schedule-selects : ∀ b is → schedule b is ⊑ is
schedule-selects b []       = done
schedule-selects b (i ∷ is) with b ≤? start i
... | yes _ = keep (schedule-selects (finish i) is)
... | no  _ = skip (schedule-selects b is)

schedule-compatible : ∀ b is → Compatible b (schedule b is)
schedule-compatible b []       = []
schedule-compatible b (i ∷ is) with b ≤? start i
... | yes p = p ∷ schedule-compatible (finish i) is
... | no  _ = schedule-compatible b is

-- An earlier bound admits everything a later one does.
earlier : ∀ {b b′ is} → b ≤ b′ → Compatible b′ is → Compatible b is
earlier p []       = []
earlier p (q ∷ cs) = ≤-trans p q ∷ cs

-- The first interval of a selection is one of the input's.
first : ∀ {P j js is} → j ∷ js ⊑ is → All P is → P j
first (skip s) (_ ∷ ps) = first s ps
first (keep s) (p ∷ _)  = p

drop-first : ∀ {j js is} → j ∷ js ⊑ is → js ⊑ is
drop-first (skip s) = skip (drop-first s)
drop-first (keep s) = skip s

-- Optimality, by the exchange argument: an optimal selection that skips
-- the greedy choice i can trade its first interval j for i, because i
-- finishes no later than j. So some optimal selection starts with i.
schedule-optimal : ∀ b is js → ByFinish is → js ⊑ is → Compatible b js →
                   intervals js ≤ intervals (schedule b is)
schedule-optimal b is       []       _          _        _ = z≤n
schedule-optimal b (i ∷ is) (j ∷ js) (le ∷ srt) sel      (p ∷ cs) with b ≤? start i
schedule-optimal b (i ∷ is) (j ∷ js) (le ∷ srt) (skip s) (p ∷ cs) | yes _ =
  s≤s (schedule-optimal (finish i) is js srt (drop-first s) (earlier (first s le) cs))
schedule-optimal b (i ∷ is) (i ∷ js) (le ∷ srt) (keep s) (p ∷ cs) | yes _ =
  s≤s (schedule-optimal (finish i) is js srt s cs)
schedule-optimal b (i ∷ is) (j ∷ js) (le ∷ srt) (skip s) (p ∷ cs) | no _ =
  schedule-optimal b is (j ∷ js) srt s (p ∷ cs)
schedule-optimal b (i ∷ is) (i ∷ js) (le ∷ srt) (keep s) (p ∷ cs) | no ¬p with ¬p p
... | ()

-- Lectures sorted by finishing time; three of them fit in one room.
lectures : List Interval
lectures = [ 1 , 4 ⟩ ∷ [ 3 , 5 ⟩ ∷ [ 0 , 6 ⟩ ∷ [ 5 , 7 ⟩ ∷ [ 3 , 9 ⟩ ∷ [ 6 , 10 ⟩ ∷ [ 8 , 11 ⟩ ∷ []

room : schedule 0 lectures ≡ [ 1 , 4 ⟩ ∷ [ 5 , 7 ⟩ ∷ [ 8 , 11 ⟩ ∷ []
room = refl
