module coin_change where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Making change with the fewest coins, for any coin system. A table holds,
-- for every amount from 0 to n, the least number of coins that make it,
-- or nothing if no combination does. Each cell is computed from the cells
-- one coin earlier. Every cell is proved correct: a number in it is
-- achieved by some combination of the coins, and no combination uses
-- fewer coins; an empty cell means that no combination exists.
--
-- The greedy method, largest coin first, is optimal for canonical systems
-- such as 1, 2, 5 but not in general. For the coins 1, 3, 4 and the
-- amount 6 it pays 4 + 1 + 1, while the table finds 3 + 3. The examples
-- compare the two by computation; nothing is proved about greedy here.

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

infix 4 _≤_ _∈_
infix 3 ¬_

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- Naturals

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

data Dec (A : Set) : Set where
  yes : A → Dec A
  no  : ¬ A → Dec A

_≤?_ : ∀ m n → Dec (m ≤ n)
zero  ≤? n     = yes z≤n
suc m ≤? zero  = no (λ ())
suc m ≤? suc n with m ≤? n
... | yes p = yes (s≤s p)
... | no ¬p = no (λ { (s≤s p) → ¬p p })

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

m≤m+n : ∀ m n → m ≤ m + n
m≤m+n zero    n = z≤n
m≤m+n (suc m) n = s≤s (m≤m+n m n)

m+n∸m : ∀ m n → (m + n) - m ≡ n
m+n∸m zero    n = refl
m+n∸m (suc m) n = m+n∸m m n

m+[n∸m] : ∀ m n → m ≤ n → m + (n - m) ≡ n
m+[n∸m] zero    n       _       = refl
m+[n∸m] (suc m) (suc n) (s≤s p) = cong suc (m+[n∸m] m n p)

min : Nat → Nat → Nat
min zero    n       = zero
min (suc m) zero    = zero
min (suc m) (suc n) = suc (min m n)

min-≤l : ∀ m n → min m n ≤ m
min-≤l zero    n       = z≤n
min-≤l (suc m) zero    = z≤n
min-≤l (suc m) (suc n) = s≤s (min-≤l m n)

min-≤r : ∀ m n → min m n ≤ n
min-≤r zero    n       = z≤n
min-≤r (suc m) zero    = z≤n
min-≤r (suc m) (suc n) = s≤s (min-≤r m n)

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

min-sel : ∀ m n → (min m n ≡ m) ⊎ (min m n ≡ n)
min-sel zero    n       = inj₁ refl
min-sel (suc m) zero    = inj₂ refl
min-sel (suc m) (suc n) with min-sel m n
... | inj₁ p = inj₁ (cong suc p)
... | inj₂ p = inj₂ (cong suc p)

------------------------------------------------------------------------
-- The specification

data _∈_ (x : Nat) : List Nat → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

-- `Makes cs a k`: k coins from cs make the amount a. A coin is positive,
-- so it is written suc c.
data Makes (cs : List Nat) : Nat → Nat → Set where
  none : Makes cs 0 0
  use  : ∀ {c a k} → suc c ∈ cs → Makes cs a k → Makes cs (suc c + a) (suc k)

-- The coins of a combination.
coins : ∀ {cs a k} → Makes cs a k → List Nat
coins none            = []
coins (use {c} _ m)   = suc c ∷ coins m

-- A cell holds at most k: it holds some m ≤ k.
record Below (e : Maybe Nat) (k : Nat) : Set where
  constructor below
  field
    m     : Nat
    holds : e ≡ just m
    least : m ≤ k

below-weaken : ∀ {e m k} → Below e m → m ≤ k → Below e k
below-weaken (below m′ h p) q = below m′ h (≤-trans p q)

-- A cell is correct for the amount a when its number is achieved and no
-- combination uses fewer coins.
record Correct (cs : List Nat) (a : Nat) (e : Maybe Nat) : Set where
  field
    achieved : ∀ {k} → e ≡ just k → Makes cs a k
    optimal  : ∀ {k} → Makes cs a k → Below e k

------------------------------------------------------------------------
-- The table

index : List (Maybe Nat) → Nat → Maybe Nat
index []       k       = nothing
index (e ∷ es) zero    = e
index (e ∷ es) (suc k) = index es k

mapM : (Nat → Nat) → Maybe Nat → Maybe Nat
mapM f nothing  = nothing
mapM f (just x) = just (f x)

minM : Maybe Nat → Maybe Nat → Maybe Nat
minM nothing  y        = y
minM (just x) nothing  = just x
minM (just x) (just y) = just (min x y)

-- The previous rows r hold the amounts a, a - 1, …, 0, so position c
-- holds the amount a - c. Coin suc c for the amount suc a leaves a - c.
candidate : List (Maybe Nat) → Nat → Nat → Maybe Nat
candidate r a zero    = nothing
candidate r a (suc c) with c ≤? a
... | yes _ = mapM suc (index r c)
... | no  _ = nothing

cell : List (Maybe Nat) → Nat → List Nat → Maybe Nat
cell r a []       = nothing
cell r a (d ∷ ds) = minM (candidate r a d) (cell r a ds)

-- The next row is consed onto the previous rows, which are passed once so
-- that they are computed once.
extend : List Nat → Nat → List (Maybe Nat) → List (Maybe Nat)
extend cs a r = cell r a cs ∷ r

rows : List Nat → Nat → List (Maybe Nat)
rows cs zero    = just 0 ∷ []
rows cs (suc a) = extend cs a (rows cs a)

minCoins : List Nat → Nat → Maybe Nat
minCoins cs n = index (rows cs n) 0

------------------------------------------------------------------------
-- Correctness of the table

-- Rows whose every cell is correct for its amount.
data Rows (cs : List Nat) : Nat → List (Maybe Nat) → Set where
  first : ∀ {e} → Correct cs 0 e → Rows cs 0 (e ∷ [])
  next  : ∀ {a e r} → Correct cs (suc a) e → Rows cs a r → Rows cs (suc a) (e ∷ r)

rows-index : ∀ {cs a r} → Rows cs a r → ∀ c → c ≤ a → Correct cs (a - c) (index r c)
rows-index (first ok)  zero    _       = ok
rows-index (next ok r) zero    _       = ok
rows-index (next ok r) (suc c) (s≤s p) = rows-index r c p

subst-amount : ∀ {cs a b k} → a ≡ b → Makes cs a k → Makes cs b k
subst-amount refl m = m

minM-sel : ∀ x y {k} → minM x y ≡ just k → (x ≡ just k) ⊎ (y ≡ just k)
minM-sel nothing  y        e = inj₂ e
minM-sel (just x) nothing  e = inj₁ e
minM-sel (just x) (just y) refl with min-sel x y
... | inj₁ p = inj₁ (cong just (sym p))
... | inj₂ p = inj₂ (cong just (sym p))

minM-≤l : ∀ {x m} y → x ≡ just m → Below (minM x y) m
minM-≤l {m = m} nothing  refl = below m refl ≤-refl
minM-≤l {m = m} (just y) refl = below (min m y) refl (min-≤l m y)

minM-≤r : ∀ x {y m} → y ≡ just m → Below (minM x y) m
minM-≤r nothing  {m = m} refl = below m refl ≤-refl
minM-≤r (just x) {m = m} refl = below (min x m) refl (min-≤r x m)

-- A number in mapM suc e is the successor of a number in e.
record Pred (e : Maybe Nat) (k : Nat) : Set where
  constructor pred
  field
    k′      : Nat
    holds   : e ≡ just k′
    is-succ : k ≡ suc k′

mapM-suc : ∀ e {k} → mapM suc e ≡ just k → Pred e k
mapM-suc nothing  ()
mapM-suc (just x) refl = pred x refl refl

-- A number in a cell is achieved: the coin it was reached with, followed
-- by a combination for the rest.
candidate-achieved : ∀ {cs a r} → Rows cs a r → ∀ d → d ∈ cs → ∀ {k} →
                     candidate r a d ≡ just k → Makes cs (suc a) k
candidate-achieved R zero    i ()
candidate-achieved {cs} {a} {r} R (suc c) i e with c ≤? a
candidate-achieved {cs} {a} {r} R (suc c) i () | no _
... | yes p with mapM-suc (index r c) e
...   | pred k′ h refl =
        subst-amount (m+[n∸m] (suc c) (suc a) (s≤s p))
                     (use i (Correct.achieved (rows-index R c p) h))

cell-achieved : ∀ {cs a r} → Rows cs a r → ∀ ds → (∀ {d} → d ∈ ds → d ∈ cs) → ∀ {k} →
                cell r a ds ≡ just k → Makes cs (suc a) k
cell-achieved R []       sub ()
cell-achieved {cs} {a} {r} R (d ∷ ds) sub e with minM-sel (candidate r a d) (cell r a ds) e
... | inj₁ e′ = candidate-achieved R d (sub here) e′
... | inj₂ e′ = cell-achieved R ds (λ i → sub (there i)) e′

-- No combination beats a cell: its first coin is one of the candidates.
candidate-eq : ∀ r c a′ {m} → index r c ≡ just m → candidate r (c + a′) (suc c) ≡ just (suc m)
candidate-eq r c a′ h with c ≤? (c + a′)
... | yes _ = cong (mapM suc) h
... | no ¬p = ⊥-elim (¬p (m≤m+n c a′))

cell-≤ : ∀ {r a d v} ds → d ∈ ds → candidate r a d ≡ just v → Below (cell r a ds) v
cell-≤ {r} {a} (d ∷ ds)  here      e = minM-≤l (cell r a ds) e
cell-≤ {r} {a} (d′ ∷ ds) (there i) e with cell-≤ ds i e
... | below m h q = below-weaken (minM-≤r (candidate r a d′) h) q

subst-correct : ∀ {cs a b e} → a ≡ b → Correct cs a e → Correct cs b e
subst-correct refl ok = ok

cell-optimal : ∀ {cs a r} → Rows cs a r → ∀ {k} → Makes cs (suc a) k → Below (cell r a cs) k
cell-optimal {cs} {r = r} R (use {c} {a′} {k′} i m)
  with Correct.optimal (subst-correct (m+n∸m c a′) (rows-index R c (m≤m+n c a′))) m
... | below n h q = below-weaken (cell-≤ cs i (candidate-eq r c a′ h)) (s≤s q)

zero-ok : ∀ cs → Correct cs 0 (just 0)
zero-ok cs = record { achieved = achieved ; optimal = optimal }
  where
  achieved : ∀ {k} → just 0 ≡ just k → Makes cs 0 k
  achieved refl = none
  optimal : ∀ {k} → Makes cs 0 k → Below (just 0) k
  optimal none = below 0 refl z≤n

rows-ok : ∀ cs a → Rows cs a (rows cs a)
rows-ok cs zero    = first (zero-ok cs)
rows-ok cs (suc a) =
  next (record { achieved = cell-achieved R cs (λ i → i) ; optimal = cell-optimal R }) R
  where
  R : Rows cs a (rows cs a)
  R = rows-ok cs a

-- The answer for every amount and every coin system is correct.
minCoins-correct : ∀ cs n → Correct cs n (minCoins cs n)
minCoins-correct cs n = rows-index (rows-ok cs n) 0 z≤n

-- An empty answer means that no combination makes the amount.
no-change : ∀ cs n → minCoins cs n ≡ nothing → ∀ {k} → ¬ Makes cs n k
no-change cs n e m with Correct.optimal (minCoins-correct cs n) m
... | below k h q with trans (sym e) h
...   | ()

------------------------------------------------------------------------
-- The greedy method

-- The first coin of cs, listed from the largest, that is at most a.
largest : List Nat → Nat → Maybe Nat
largest []       a = nothing
largest (zero  ∷ cs) a = largest cs a
largest (suc c ∷ cs) a with suc c ≤? a
... | yes _ = just (suc c)
... | no  _ = largest cs a

-- Pay with the largest coin that fits until nothing is left, or until no
-- coin fits. The fuel is the amount, since every coin is at least 1.
greedy : List Nat → Nat → Nat → List Nat
greedy cs zero    a = []
greedy cs (suc f) a with largest cs a
... | nothing = []
... | just c  = c ∷ greedy cs f (a - c)

length : List Nat → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

------------------------------------------------------------------------
-- Examples

-- With the coins 1, 3, 4, six is two threes; greedy pays three coins.
six : minCoins (1 ∷ 3 ∷ 4 ∷ []) 6 ≡ just 2
six = refl

six-coins : coins (Correct.achieved (minCoins-correct (1 ∷ 3 ∷ 4 ∷ []) 6) refl) ≡ 3 ∷ 3 ∷ []
six-coins = refl

six-greedy : greedy (4 ∷ 3 ∷ 1 ∷ []) 6 6 ≡ 4 ∷ 1 ∷ 1 ∷ []
six-greedy = refl

-- So greedy is not optimal for 1, 3, 4: no combination uses fewer than
-- two coins, and greedy uses three.
at-least-two : ∀ {k} → Makes (1 ∷ 3 ∷ 4 ∷ []) 6 k → 2 ≤ k
at-least-two m with Correct.optimal (minCoins-correct (1 ∷ 3 ∷ 4 ∷ []) 6) m
... | below .2 refl q = q

-- With 3 and 5 alone, 7 cannot be paid at all.
seven : ∀ {k} → ¬ Makes (3 ∷ 5 ∷ []) 7 k
seven = no-change (3 ∷ 5 ∷ []) 7 refl

-- For the canonical coins 1, 2, 5, greedy agrees with the table on the
-- amounts 0 to 15, checked by computation.
amounts : Nat → List Nat
amounts zero    = []
amounts (suc n) = n ∷ amounts n

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

canonical : map (λ n → just (length (greedy (5 ∷ 2 ∷ 1 ∷ []) n n))) (amounts 16)
          ≡ map (minCoins (1 ∷ 2 ∷ 5 ∷ [])) (amounts 16)
canonical = refl
