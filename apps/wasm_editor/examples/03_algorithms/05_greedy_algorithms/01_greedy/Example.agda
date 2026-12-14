module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Greedy change-making: always take the largest coin that fits. For the
-- coin system {1, 2, 5} this is proved feasible (the coins add up to the
-- amount) and optimal (no list of coins with the same total is shorter).
-- The proof covers this coin system only; greedy fails for others.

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
