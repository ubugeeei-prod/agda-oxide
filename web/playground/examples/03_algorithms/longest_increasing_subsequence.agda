module longest_increasing_subsequence where

open import Agda.Builtin.Nat using (Nat; zero; suc; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The longest strictly increasing subsequence of a list of naturals.
--
--   1. A specification by plain recursion: for each element, either take
--      it (if it is above the bound) or skip it, and keep the longer
--      result. It takes exponential time.
--   2. Theorems: the specification returns an increasing subsequence, and
--      no increasing subsequence is longer. Both hold for every input.
--   3. A dynamic program that tabulates one row per suffix in quadratic
--      time, proved to return an increasing subsequence of exactly the
--      optimal length. So it is optimal too.

------------------------------------------------------------------------
-- Preliminaries

data ⊥ : Set where

T : Bool → Set
T true  = ⊤
T false = ⊥

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-pred : ∀ {m n} → suc m ≤ n → m ≤ n
≤-pred (s≤s z≤n)     = z≤n
≤-pred (s≤s (s≤s p)) = s≤s (≤-pred (s≤s p))

≤-irrefl : ∀ {n} → suc n ≤ n → ⊥
≤-irrefl (s≤s p) = ≤-irrefl p

-- The builtin test `n < suc m` decides n ≤ m.
<-true : ∀ m n → (n < suc m) ≡ true → n ≤ m
<-true m       zero    _ = z≤n
<-true zero    (suc n) ()
<-true (suc m) (suc n) e = s≤s (<-true m n e)

<-false : ∀ m n → (n < suc m) ≡ false → suc m ≤ n
<-false zero    zero    ()
<-false zero    (suc n) _ = s≤s z≤n
<-false (suc m) zero    ()
<-false (suc m) (suc n) e = s≤s (<-false m n e)

<-complete : ∀ {m n} → n ≤ m → (n < suc m) ≡ true
<-complete {m}     {zero}  _       = refl
<-complete {suc m} {suc n} (s≤s p) = <-complete p

length : List Nat → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

-- Subsequences keep or skip each element of the input, in order.
infix 4 _⊑_
data _⊑_ : List Nat → List Nat → Set where
  done : ∀ {ys} → [] ⊑ ys
  skip : ∀ {xs ys y} → xs ⊑ ys → xs ⊑ y ∷ ys
  keep : ∀ {xs ys x} → xs ⊑ ys → x ∷ xs ⊑ x ∷ ys

-- Above b xs: xs is strictly increasing and starts at b or above.
-- The increasing lists are those above 0.
data Above (b : Nat) : List Nat → Set where
  []  : Above b []
  _∷_ : ∀ {x xs} → b ≤ x → Above (suc x) xs → Above b (x ∷ xs)

------------------------------------------------------------------------
-- The longer of two lists

select : Bool → List Nat → List Nat → List Nat
select true  a b = a
select false a b = b

-- The longer of two candidates, preferring the first on ties.
longer : List Nat → List Nat → List Nat
longer a b = select (length b < suc (length a)) a b

-- Any property of both candidates holds of the chosen one.
longer-keeps : (P : List Nat → Set) → ∀ {a b} → P a → P b → P (longer a b)
longer-keeps P {a} {b} pa pb = go (length b < suc (length a))
  where
    go : ∀ c → P (select c a b)
    go true  = pa
    go false = pb

select-left : ∀ c a b → c ≡ (length b < suc (length a)) → length a ≤ length (select c a b)
select-left true  a b _ = ≤-refl
select-left false a b e = ≤-pred (<-false (length a) (length b) (sym e))

select-right : ∀ c a b → c ≡ (length b < suc (length a)) → length b ≤ length (select c a b)
select-right true  a b e = <-true (length a) (length b) (sym e)
select-right false a b _ = ≤-refl

longer-left : ∀ a b → length a ≤ length (longer a b)
longer-left a b = select-left _ a b refl

longer-right : ∀ a b → length b ≤ length (longer a b)
longer-right a b = select-right _ a b refl

-- The length of the result depends only on the lengths of the candidates.
longer-cong : ∀ {a b a′ b′} → length a ≡ length a′ → length b ≡ length b′ →
              length (longer a b) ≡ length (longer a′ b′)
longer-cong {a} {b} {a′} {b′} p q =
  trans (go (length b < suc (length a)))
        (cong (λ c → length (select c a′ b′)) (cong₂ (λ m n → n < suc m) p q))
  where
    go : ∀ c → length (select c a b) ≡ length (select c a′ b′)
    go true  = p
    go false = q

longer-[] : ∀ p → length (longer [] p) ≡ length p
longer-[] []      = refl
longer-[] (_ ∷ _) = refl

------------------------------------------------------------------------
-- The specification

-- Take x, if the bound allows it, followed by the best continuation above
-- x; or skip x. Keep the longer of the two.
step : Bool → Nat → List Nat → List Nat → List Nat
step true  x taken skipped = longer (x ∷ taken) skipped
step false x taken skipped = skipped

lisFrom : Nat → List Nat → List Nat
lisFrom b []       = []
lisFrom b (x ∷ xs) = step (b < suc x) x (lisFrom (suc x) xs) (lisFrom b xs)

step-keeps : (P : List Nat → Set) → ∀ c x {t s} → (T c → P (x ∷ t)) → P s → P (step c x t s)
step-keeps P true  x pt ps = longer-keeps P (pt tt) ps
step-keeps P false x pt ps = ps

T-≡ : ∀ {c} → T c → c ≡ true
T-≡ {true} _ = refl

-- The specification returns a subsequence ...
lisFrom-sub : ∀ b xs → lisFrom b xs ⊑ xs
lisFrom-sub b []       = done
lisFrom-sub b (x ∷ xs) =
  step-keeps (_⊑ x ∷ xs) (b < suc x) x
    (λ _ → keep (lisFrom-sub (suc x) xs)) (skip (lisFrom-sub b xs))

-- ... that is increasing above the bound ...
lisFrom-above : ∀ b xs → Above b (lisFrom b xs)
lisFrom-above b []       = []
lisFrom-above b (x ∷ xs) =
  step-keeps (Above b) (b < suc x) x
    (λ c → <-true x b (T-≡ c) ∷ lisFrom-above (suc x) xs) (lisFrom-above b xs)

step-skipped : ∀ c x t s → length s ≤ length (step c x t s)
step-skipped true  x t s = longer-right (x ∷ t) s
step-skipped false x t s = ≤-refl

step-taken : ∀ c x t s → c ≡ true → suc (length t) ≤ length (step c x t s)
step-taken true x t s _ = longer-left (x ∷ t) s

-- ... and at least as long as every increasing subsequence above the bound.
lisFrom-optimal : ∀ {b ys xs} → ys ⊑ xs → Above b ys → length ys ≤ length (lisFrom b xs)
lisFrom-optimal done _ = z≤n
lisFrom-optimal {b} (skip {ys = xs} {y = x} s) above =
  ≤-trans (lisFrom-optimal s above)
          (step-skipped (b < suc x) x (lisFrom (suc x) xs) (lisFrom b xs))
lisFrom-optimal {b} (keep {xs = ys} {ys = xs} {x = x} s) (b≤x ∷ above) =
  ≤-trans (s≤s (lisFrom-optimal s above))
          (step-taken (b < suc x) x (lisFrom (suc x) xs) (lisFrom b xs) (<-complete b≤x))

------------------------------------------------------------------------
-- The dynamic program

-- A row may follow x if it is empty or starts above x.
follow : Nat → List Nat → List Nat
follow x []       = []
follow x (y ∷ ys) = select (x < y) (y ∷ ys) []

-- The longest row that may follow x.
pick : Nat → List (List Nat) → List Nat
pick x []       = []
pick x (r ∷ rs) = longer (follow x r) (pick x rs)

-- One row for each suffix y ∷ ys: y followed by the longest row that may
-- follow it. Each row is computed once, from the rows after it.
table : List Nat → List (List Nat)
table []       = []
table (x ∷ xs) = (x ∷ pick x (table xs)) ∷ table xs

best : List (List Nat) → List Nat
best []       = []
best (r ∷ rs) = longer r (best rs)

lis : List Nat → List Nat
lis xs = best (table xs)

-- Rows that may follow x are exactly the continuations the specification
-- considers above x, so they have the same best length.
pick-length : ∀ xs x → length (pick x (table xs)) ≡ length (lisFrom (suc x) xs)
pick-length []       x = refl
pick-length (y ∷ ys) x = go (x < y)
  where
    row = pick y (table ys)
    go : ∀ c → length (longer (select c (y ∷ row) []) (pick x (table ys)))
             ≡ length (step c y (lisFrom (suc y) ys) (lisFrom (suc x) ys))
    go true  = longer-cong (cong suc (pick-length ys y)) (pick-length ys x)
    go false = trans (longer-[] (pick x (table ys))) (pick-length ys x)

-- The program finds the optimal length.
lis-length : ∀ xs → length (lis xs) ≡ length (lisFrom 0 xs)
lis-length []       = refl
lis-length (y ∷ ys) = longer-cong (cong suc (pick-length ys y)) (lis-length ys)

-- Every row is an increasing subsequence of the input.
record Good (b : Nat) (xs r : List Nat) : Set where
  constructor good
  field
    sub : r ⊑ xs
    inc : Above b r

data AllRows (P : List Nat → Set) : List (List Nat) → Set where
  []  : AllRows P []
  _∷_ : ∀ {r rs} → P r → AllRows P rs → AllRows P (r ∷ rs)

skip-rows : ∀ {y xs rs} → AllRows (Good 0 xs) rs → AllRows (Good 0 (y ∷ xs)) rs
skip-rows []                = []
skip-rows (good s i ∷ rows) = good (skip s) i ∷ skip-rows rows

follow-good : ∀ x {xs} r → Good 0 xs r → Good (suc x) xs (follow x r)
follow-good x []       (good s _)          = good s []
follow-good x {xs} (y ∷ ys) (good s (_ ∷ rest)) = go (x < y) refl
  where
    go : ∀ c → (x < y) ≡ c → Good (suc x) xs (select c (y ∷ ys) [])
    go true  e = good s (<-true y (suc x) e ∷ rest)
    go false _ = good done []

pick-good : ∀ x {xs rs} → AllRows (Good 0 xs) rs → Good (suc x) xs (pick x rs)
pick-good x []             = good done []
pick-good x (_∷_ {r} g gs) = longer-keeps (Good (suc x) _) (follow-good x r g) (pick-good x gs)

table-good : ∀ xs → AllRows (Good 0 xs) (table xs)
table-good []       = []
table-good (x ∷ xs) =
  good (keep (Good.sub row)) (z≤n ∷ Good.inc row) ∷ skip-rows (table-good xs)
  where
    row = pick-good x (table-good xs)

best-good : ∀ {xs rs} → AllRows (Good 0 xs) rs → Good 0 xs (best rs)
best-good []       = good done []
best-good (g ∷ gs) = longer-keeps (Good 0 _) g (best-good gs)

------------------------------------------------------------------------
-- The theorems for the dynamic program

lis-subsequence : ∀ xs → lis xs ⊑ xs
lis-subsequence xs = Good.sub (best-good (table-good xs))

lis-increasing : ∀ xs → Above 0 (lis xs)
lis-increasing xs = Good.inc (best-good (table-good xs))

-- No increasing subsequence of the input is longer than `lis xs`.
lis-optimal : ∀ xs ys → ys ⊑ xs → Above 0 ys → length ys ≤ length (lis xs)
lis-optimal xs ys s a =
  ≤-trans (lisFrom-optimal s a) (subst-≤ (sym (lis-length xs)))
  where
    subst-≤ : ∀ {m n} → m ≡ n → m ≤ n
    subst-≤ refl = ≤-refl

------------------------------------------------------------------------
-- Examples

digits : List Nat
digits = 3 ∷ 1 ∷ 4 ∷ 1 ∷ 5 ∷ 9 ∷ 2 ∷ 6 ∷ []

lis-digits : lis digits ≡ 3 ∷ 4 ∷ 5 ∷ 9 ∷ []
lis-digits = refl

spec-digits : length (lisFrom 0 digits) ≡ 4
spec-digits = refl

mixed : List Nat
mixed = 10 ∷ 9 ∷ 2 ∷ 5 ∷ 3 ∷ 7 ∷ 101 ∷ 18 ∷ []

lis-mixed : lis mixed ≡ 2 ∷ 5 ∷ 7 ∷ 101 ∷ []
lis-mixed = refl
