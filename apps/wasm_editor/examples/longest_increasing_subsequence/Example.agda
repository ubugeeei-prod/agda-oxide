module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The longest strictly increasing subsequence, by dynamic programming over
-- suffixes. Proved for every input: the result is a strictly increasing
-- subsequence. Optimality is only checked, against exhaustive search.

data ⊥ : Set where

T : Bool → Set
T true  = ⊤
T false = ⊥

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

-- The builtin comparison agrees with the order.
<-sound : ∀ x y → T (x < y) → suc x ≤ y
<-sound zero    (suc y) _ = s≤s z≤n
<-sound (suc x) (suc y) p = s≤s (<-sound x y p)

-- Subsequences keep or skip each element of the input in order.
infix 4 _⊑_
data _⊑_ : List Nat → List Nat → Set where
  done : ∀ {ys} → [] ⊑ ys
  skip : ∀ {xs ys y} → xs ⊑ ys → xs ⊑ y ∷ ys
  keep : ∀ {xs ys x} → xs ⊑ ys → x ∷ xs ⊑ x ∷ ys

-- Above b xs: xs is strictly increasing from b on. Increasing is Above 0.
data Above (b : Nat) : List Nat → Set where
  []  : Above b []
  _∷_ : ∀ {x xs} → b ≤ x → Above (suc x) xs → Above b (x ∷ xs)

length : List Nat → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

select : Bool → List Nat → List Nat → List Nat
select true  a b = a
select false a b = b

-- The longer of two candidates, preferring the first on ties.
longer : List Nat → List Nat → List Nat
longer a b = select (length b < suc (length a)) a b

-- A property of both candidates, the first needed only if selected.
select-keeps : (P : List Nat → Set) → ∀ c {a b} → (T c → P a) → P b → P (select c a b)
select-keeps P true  pa pb = pa tt
select-keeps P false pa pb = pb

-- A row may follow x if it is empty or starts above x.
follow : Nat → List Nat → List Nat
follow x []       = []
follow x (y ∷ ys) = select (x < y) (y ∷ ys) []

-- The longest row that may follow x.
pick : Nat → List (List Nat) → List Nat
pick x []       = []
pick x (r ∷ rs) = longer (follow x r) (pick x rs)

-- Row y ∷ r for each suffix y ∷ ys: r is the longest row that may follow y.
table : List Nat → List (List Nat)
table []       = []
table (x ∷ xs) = (x ∷ pick x (table xs)) ∷ table xs

best : List (List Nat) → List Nat
best []       = []
best (r ∷ rs) = longer r (best rs)
lis : List Nat → List Nat
lis xs = best (table xs)

-- Every row is an increasing subsequence of the input.
record Good (b : Nat) (xs r : List Nat) : Set where
  constructor good
  field
    sub : r ⊑ xs
    inc : Above b r

data All (P : List Nat → Set) : List (List Nat) → Set where
  []  : All P []
  _∷_ : ∀ {r rs} → P r → All P rs → All P (r ∷ rs)

weaken : ∀ {y xs rs} → All (Good 0 xs) rs → All (Good 0 (y ∷ xs)) rs
weaken []                = []
weaken (good s i ∷ rows) = good (skip s) i ∷ weaken rows

follow-good : ∀ x {xs} r → Good 0 xs r → Good (suc x) xs (follow x r)
follow-good x []       (good s _) = good s []
follow-good x (y ∷ ys) (good s (_ ∷ rest)) =
  select-keeps (Good (suc x) _) (x < y) (λ x<y → good s (<-sound x y x<y ∷ rest)) (good done [])

pick-good : ∀ x {xs rs} → All (Good 0 xs) rs → Good (suc x) xs (pick x rs)
pick-good x {xs} []             = good done []
pick-good x {xs} (_∷_ {r} g gs) =
  select-keeps (Good (suc x) xs) _ (λ _ → follow-good x r g) (pick-good x gs)

table-good : ∀ xs → All (Good 0 xs) (table xs)
table-good []       = []
table-good (x ∷ xs) =
  good (keep (Good.sub row)) (z≤n ∷ Good.inc row) ∷ weaken (table-good xs)
  where
  row = pick-good x (table-good xs)

best-good : ∀ {xs rs} → All (Good 0 xs) rs → Good 0 xs (best rs)
best-good {xs} []       = good done []
best-good {xs} (g ∷ gs) = select-keeps (Good 0 xs) _ (λ _ → g) (best-good gs)

-- The theorem: lis xs is a strictly increasing subsequence of xs.
lis-good : ∀ xs → Good 0 xs (lis xs)
lis-good xs = best-good (table-good xs)

-- The specification: the longest of all 2ⁿ increasing subsequences.
extend : Nat → List (List Nat) → List (List Nat)
extend x []       = []
extend x (s ∷ ss) = (x ∷ s) ∷ s ∷ extend x ss

subsequences : List Nat → List (List Nat)
subsequences []       = [] ∷ []
subsequences (x ∷ xs) = extend x (subsequences xs)

increasing : Nat → List Nat → Bool
increasing b []       = true
increasing b (x ∷ xs) with b < suc x
... | true  = increasing (suc x) xs
... | false = false

consider : List Nat → List Nat → List Nat
consider s rest = select (increasing 0 s) (longer s rest) rest
longest : List (List Nat) → List Nat
longest []       = []
longest (s ∷ ss) = consider s (longest ss)

digits : List Nat
digits = 3 ∷ 1 ∷ 4 ∷ 1 ∷ 5 ∷ 9 ∷ 2 ∷ 6 ∷ []

lis-digits : lis digits ≡ 3 ∷ 4 ∷ 5 ∷ 9 ∷ []
lis-digits = refl
optimal-digits : length (lis digits) ≡ length (longest (subsequences digits))
optimal-digits = refl

mixed : List Nat
mixed = 10 ∷ 9 ∷ 2 ∷ 5 ∷ 3 ∷ 7 ∷ 101 ∷ 18 ∷ []
optimal-mixed : length (lis mixed) ≡ length (longest (subsequences mixed))
optimal-mixed = refl
