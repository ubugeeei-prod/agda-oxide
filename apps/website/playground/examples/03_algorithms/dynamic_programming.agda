module dynamic_programming where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _<_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Dynamic programming replaces a recursion that recomputes subproblems by
-- a table built bottom-up. Each table is proved equal to the recurrence.
--
--   1. Fibonacci numbers, with a two-entry window.
--   2. Binomial coefficients, one row of Pascal's triangle at a time.
--   3. The longest common subsequence of two lists: the recurrence is
--      proved to return a common subsequence that no common subsequence
--      exceeds, and the table is proved to agree with the recurrence
--      everywhere.

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

------------------------------------------------------------------------
-- Fibonacci: the naive recurrence makes an exponential number of calls.

fib : Nat → Nat
fib 0             = 0
fib 1             = 1
fib (suc (suc n)) = fib n + fib (suc n)

-- The table keeps only the last two entries, so n steps suffice.
step : Nat × Nat → Nat × Nat
step (a , b) = b , a + b

iterate : Nat → Nat × Nat → Nat × Nat
iterate zero    p = p
iterate (suc n) p = step (iterate n p)

table : Nat → Nat × Nat
table n = iterate n (0 , 1)

fst : Nat × Nat → Nat
fst (a , _) = a

-- Invariant: after n steps the window holds fib n and fib (n + 1).
table-correct : ∀ n → table n ≡ (fib n , fib (suc n))
table-correct zero    = refl
table-correct (suc n) = cong step (table-correct n)

fib-fast : ∀ n → fst (table n) ≡ fib n
fib-fast n = cong fst (table-correct n)

------------------------------------------------------------------------
-- Binomial coefficients: Pascal's rule as a recurrence ...

choose : Nat → Nat → Nat
choose _       zero    = 1
choose zero    (suc k) = 0
choose (suc n) (suc k) = choose n k + choose n (suc k)

-- ... and as a table, one row at a time. Missing entries read as 0.
get : List Nat → Nat → Nat
get []       _       = 0
get (x ∷ xs) zero    = x
get (x ∷ xs) (suc k) = get xs k

-- Pointwise sum of two rows of possibly different lengths.
add : List Nat → List Nat → List Nat
add []       ys       = ys
add (x ∷ xs) []       = x ∷ xs
add (x ∷ xs) (y ∷ ys) = x + y ∷ add xs ys

+-identityʳ : ∀ n → n + 0 ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

get-add : ∀ xs ys k → get (add xs ys) k ≡ get xs k + get ys k
get-add []       ys       k       = refl
get-add (x ∷ xs) []       zero    = sym (+-identityʳ x)
get-add (x ∷ xs) []       (suc k) = sym (+-identityʳ (get xs k))
get-add (x ∷ xs) (y ∷ ys) zero    = refl
get-add (x ∷ xs) (y ∷ ys) (suc k) = get-add xs ys k

-- Each row is the previous one added to itself shifted by one place.
next : List Nat → List Nat
next r = add (0 ∷ r) r

row : Nat → List Nat
row zero    = 1 ∷ []
row (suc n) = next (row n)

-- The table agrees with the recurrence at every position, including the
-- zeros beyond the end of each row.
row-correct : ∀ n k → get (row n) k ≡ choose n k
row-correct zero    zero    = refl
row-correct zero    (suc k) = refl
row-correct (suc n) zero    = trans (get-add (0 ∷ row n) (row n) zero) (row-correct n zero)
row-correct (suc n) (suc k) =
  trans (get-add (0 ∷ row n) (row n) (suc k))
        (cong₂ _+_ (row-correct n k) (row-correct n (suc k)))

pascal : row 4 ≡ 1 ∷ 4 ∷ 6 ∷ 4 ∷ 1 ∷ []
pascal = refl

------------------------------------------------------------------------
-- Longest common subsequence: the recurrence

data ⊥ : Set where

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

≤-pred : ∀ {m n} → suc m ≤ n → m ≤ n
≤-pred (s≤s p) = ≤-step p

<-true : ∀ m n → (n < suc m) ≡ true → n ≤ m
<-true m       zero    _ = z≤n
<-true zero    (suc n) ()
<-true (suc m) (suc n) e = s≤s (<-true m n e)

<-false : ∀ m n → (n < suc m) ≡ false → suc m ≤ n
<-false zero    zero    ()
<-false zero    (suc n) _ = s≤s z≤n
<-false (suc m) zero    ()
<-false (suc m) (suc n) e = s≤s (<-false m n e)

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero    zero    _ = refl
==-sound (suc m) (suc n) e = cong suc (==-sound m n e)
==-sound zero    (suc n) ()
==-sound (suc m) zero    ()

==-refl : ∀ n → (n == n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

length : List Nat → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

-- Subsequences keep or skip each element, in order.
infix 4 _⊑_
data _⊑_ : List Nat → List Nat → Set where
  done : ∀ {ys} → [] ⊑ ys
  skip : ∀ {xs ys y} → xs ⊑ ys → xs ⊑ y ∷ ys
  keep : ∀ {xs ys x} → xs ⊑ ys → x ∷ xs ⊑ x ∷ ys

⊑-tail : ∀ {x zs ys} → x ∷ zs ⊑ ys → zs ⊑ ys
⊑-tail (skip p) = skip (⊑-tail p)
⊑-tail (keep p) = skip p

select : Bool → List Nat → List Nat → List Nat
select true  a b = a
select false a b = b

-- The longer of two candidates, preferring the first on ties.
longer : List Nat → List Nat → List Nat
longer a b = select (length b < suc (length a)) a b

longer-keeps : (P : List Nat → Set) → ∀ {a b} → P a → P b → P (longer a b)
longer-keeps P {a} {b} pa pb = go (length b < suc (length a))
  where
    go : ∀ c → P (select c a b)
    go true  = pa
    go false = pb

longer-left : ∀ a b → length a ≤ length (longer a b)
longer-left a b = go (length b < suc (length a)) refl
  where
    go : ∀ c → (length b < suc (length a)) ≡ c → length a ≤ length (select c a b)
    go true  _ = ≤-refl
    go false e = ≤-pred (<-false (length a) (length b) e)

longer-right : ∀ a b → length b ≤ length (longer a b)
longer-right a b = go (length b < suc (length a)) refl
  where
    go : ∀ c → (length b < suc (length a)) ≡ c → length b ≤ length (select c a b)
    go true  e = <-true (length a) (length b) e
    go false _ = ≤-refl

-- At x ∷ xs against y ∷ ys: if the heads agree, keep the head and solve
-- the tails (the diagonal); otherwise the better of dropping x (up) or
-- dropping y (left).
lcsStep : Bool → Nat → List Nat → List Nat → List Nat → List Nat
lcsStep true  x diag up left = x ∷ diag
lcsStep false x diag up left = longer up left

lcs : List Nat → List Nat → List Nat
lcs []       ys       = []
lcs (x ∷ xs) []       = []
lcs (x ∷ xs) (y ∷ ys) = lcsStep (x == y) x (lcs xs ys) (lcs xs (y ∷ ys)) (lcs (x ∷ xs) ys)

record Common (xs ys zs : List Nat) : Set where
  constructor common
  field
    left  : zs ⊑ xs
    right : zs ⊑ ys

-- One step of the proof that the recurrence returns a common
-- subsequence, given the results for the three smaller problems.
common-step : ∀ x y xs ys c → (x == y) ≡ c → ∀ {diag up left} →
              Common xs ys diag → Common xs (y ∷ ys) up → Common (x ∷ xs) ys left →
              Common (x ∷ xs) (y ∷ ys) (lcsStep c x diag up left)
common-step x y xs ys true e d u l with ==-sound x y e
... | refl = common (keep (Common.left d)) (keep (Common.right d))
common-step x y xs ys false e d u l =
  longer-keeps (Common (x ∷ xs) (y ∷ ys))
    (common (skip (Common.left u)) (Common.right u))
    (common (Common.left l) (skip (Common.right l)))

lcs-common : ∀ xs ys → Common xs ys (lcs xs ys)
lcs-common []       ys       = common done done
lcs-common (x ∷ xs) []       = common done done
lcs-common (x ∷ xs) (y ∷ ys) =
  common-step x y xs ys (x == y) refl
    (lcs-common xs ys) (lcs-common xs (y ∷ ys)) (lcs-common (x ∷ xs) ys)

-- One step of the optimality proof, given the bounds for the three
-- smaller problems.
Bound : List Nat → List Nat → List Nat → Set
Bound xs ys r = ∀ zs → zs ⊑ xs → zs ⊑ ys → length zs ≤ length r

optimal-step : ∀ x y xs ys c → (x == y) ≡ c → ∀ {diag up left} →
               Bound xs ys diag → Bound xs (y ∷ ys) up → Bound (x ∷ xs) ys left →
               Bound (x ∷ xs) (y ∷ ys) (lcsStep c x diag up left)
optimal-step x y xs ys c e d u l []       p q = z≤n
optimal-step x y xs ys true e d u l (z ∷ zs) (keep p) (keep q) = s≤s (d zs p q)
optimal-step x y xs ys true e d u l (z ∷ zs) (keep p) (skip q) = s≤s (d zs p (⊑-tail q))
optimal-step x y xs ys true e d u l (z ∷ zs) (skip p) (keep q) = s≤s (d zs (⊑-tail p) q)
optimal-step x y xs ys true e d u l (z ∷ zs) (skip p) (skip q) = ≤-step (d (z ∷ zs) p q)
optimal-step x y xs ys false e {up = up} {left} d u l (z ∷ zs) (skip p) q =
  ≤-trans (u (z ∷ zs) p q) (longer-left up left)
optimal-step x y xs ys false e {up = up} {left} d u l (z ∷ zs) (keep p) (skip q) =
  ≤-trans (l (z ∷ zs) (keep p) q) (longer-right up left)
optimal-step x x xs ys false e d u l (x ∷ zs) (keep p) (keep q) with trans (sym (==-refl x)) e
... | ()

-- No common subsequence is longer than the recurrence's answer.
lcs-optimal : ∀ xs ys → Bound xs ys (lcs xs ys)
lcs-optimal []       ys       []       p    q    = z≤n
lcs-optimal []       ys       (z ∷ zs) ()   q
lcs-optimal (x ∷ xs) []       []       p    q    = z≤n
lcs-optimal (x ∷ xs) []       (z ∷ zs) p    ()
lcs-optimal (x ∷ xs) (y ∷ ys) =
  optimal-step x y xs ys (x == y) refl
    (lcs-optimal xs ys) (lcs-optimal xs (y ∷ ys)) (lcs-optimal (x ∷ xs) ys)

------------------------------------------------------------------------
-- Longest common subsequence: the table

-- Row xs ys lists lcs xs s for every suffix s of ys, longest first.
suffixRow : List Nat → List Nat → List (List Nat)
suffixRow xs []       = lcs xs [] ∷ []
suffixRow xs (y ∷ ys) = lcs xs (y ∷ ys) ∷ suffixRow xs ys

headRow : List (List Nat) → List Nat
headRow []      = []
headRow (r ∷ _) = r

-- The row for x ∷ xs, computed right to left from the row for xs. Each
-- cell reads three neighbours, so the table costs O(|xs| · |ys|) cells.
cell : Nat → Nat → List Nat → List (List Nat) → List (List Nat) → List (List Nat)
cell x y up below new = lcsStep (x == y) x (headRow below) up (headRow new) ∷ new

nextRow : Nat → List Nat → List (List Nat) → List (List Nat)
nextRow x []       _            = [] ∷ []
nextRow x (y ∷ ys) []           = [] ∷ []
nextRow x (y ∷ ys) (up ∷ below) = cell x y up below (nextRow x ys below)

emptyRow : List Nat → List (List Nat)
emptyRow []       = [] ∷ []
emptyRow (y ∷ ys) = [] ∷ emptyRow ys

lcsTable : List Nat → List Nat → List (List Nat)
lcsTable []       ys = emptyRow ys
lcsTable (x ∷ xs) ys = nextRow x ys (lcsTable xs ys)

lcsDP : List Nat → List Nat → List Nat
lcsDP xs ys = headRow (lcsTable xs ys)

headRow-suffix : ∀ xs ys → headRow (suffixRow xs ys) ≡ lcs xs ys
headRow-suffix xs []       = refl
headRow-suffix xs (y ∷ ys) = refl

emptyRow-correct : ∀ ys → emptyRow ys ≡ suffixRow [] ys
emptyRow-correct []       = refl
emptyRow-correct (y ∷ ys) = cong ([] ∷_) (emptyRow-correct ys)

nextRow-correct : ∀ x xs ys → nextRow x ys (suffixRow xs ys) ≡ suffixRow (x ∷ xs) ys
nextRow-correct x xs []       = refl
nextRow-correct x xs (y ∷ ys) =
  trans (cong (cell x y (lcs xs (y ∷ ys)) (suffixRow xs ys)) (nextRow-correct x xs ys))
        (cong₂ (λ d l → lcsStep (x == y) x d (lcs xs (y ∷ ys)) l ∷ suffixRow (x ∷ xs) ys)
               (headRow-suffix xs ys) (headRow-suffix (x ∷ xs) ys))

-- The whole table agrees with the recurrence, so its corner is the answer.
lcsTable-correct : ∀ xs ys → lcsTable xs ys ≡ suffixRow xs ys
lcsTable-correct []       ys = emptyRow-correct ys
lcsTable-correct (x ∷ xs) ys =
  trans (cong (nextRow x ys) (lcsTable-correct xs ys)) (nextRow-correct x xs ys)

lcsDP-correct : ∀ xs ys → lcsDP xs ys ≡ lcs xs ys
lcsDP-correct xs ys = trans (cong headRow (lcsTable-correct xs ys)) (headRow-suffix xs ys)

lcsDP-optimal : ∀ xs ys zs → zs ⊑ xs → zs ⊑ ys → length zs ≤ length (lcsDP xs ys)
lcsDP-optimal xs ys zs p q with lcsDP xs ys | lcsDP-correct xs ys
... | _ | refl = lcs-optimal xs ys zs p q

lcsDP-common : ∀ xs ys → Common xs ys (lcsDP xs ys)
lcsDP-common xs ys with lcsDP xs ys | lcsDP-correct xs ys
... | _ | refl = lcs-common xs ys

dna : lcsDP (1 ∷ 3 ∷ 4 ∷ 1 ∷ 2 ∷ 1 ∷ 3 ∷ []) (3 ∷ 4 ∷ 1 ∷ 2 ∷ 1 ∷ 3 ∷ 3 ∷ []) ≡ 3 ∷ 4 ∷ 1 ∷ 2 ∷ 1 ∷ 3 ∷ []
dna = refl
