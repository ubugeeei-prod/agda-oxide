module subset_sum where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Subset sum by dynamic programming. A table of booleans records, for
-- every target from 0 to T, whether some sublist of the numbers sums to
-- it; one row is computed per number from the previous row. The table is
-- proved equal to a recurrence, the recurrence is proved sound (a true
-- cell comes with a sublist that sums to its target) and complete (every
-- sublist's sum has a true cell), and together they decide the problem.
-- The backtracking example searches the same space without a table.

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

infix 4 _≤_ _⊑_
infix 3 ¬_
infixr 5 _||_

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- Naturals and booleans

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

∸-≤ : ∀ m n → m - n ≤ m
∸-≤ m       zero    = ≤-refl
∸-≤ zero    (suc n) = z≤n
∸-≤ (suc m) (suc n) = ≤-trans (∸-≤ m n) (≤-step m)
  where
  ≤-step : ∀ k → k ≤ suc k
  ≤-step zero    = z≤n
  ≤-step (suc k) = s≤s (≤-step k)

m+n∸m : ∀ m n → (m + n) - m ≡ n
m+n∸m zero    n = refl
m+n∸m (suc m) n = m+n∸m m n

m+[n∸m] : ∀ m n → m ≤ n → m + (n - m) ≡ n
m+[n∸m] zero    n       _       = refl
m+[n∸m] (suc m) (suc n) (s≤s p) = cong suc (m+[n∸m] m n p)

_||_ : Bool → Bool → Bool
true  || _ = true
false || b = b

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

||-split : ∀ a {b} → a || b ≡ true → (a ≡ true) ⊎ (b ≡ true)
||-split true  _ = inj₁ refl
||-split false e = inj₂ e

||-left : ∀ {a} b → a ≡ true → a || b ≡ true
||-left b refl = refl

||-right : ∀ a {b} → b ≡ true → a || b ≡ true
||-right true  _ = refl
||-right false e = e

isZero : Nat → Bool
isZero zero    = true
isZero (suc _) = false

------------------------------------------------------------------------
-- The specification

data _⊑_ : List Nat → List Nat → Set where
  []   : [] ⊑ []
  keep : ∀ {x S xs} → S ⊑ xs → x ∷ S ⊑ x ∷ xs
  skip : ∀ {x S xs} → S ⊑ xs → S ⊑ x ∷ xs

sum : List Nat → Nat
sum []       = 0
sum (x ∷ xs) = x + sum xs

-- A sublist of xs that sums to t.
record Subset (xs : List Nat) (t : Nat) : Set where
  constructor subset
  field
    chosen : List Nat
    sub    : chosen ⊑ xs
    total  : sum chosen ≡ t

------------------------------------------------------------------------
-- The recurrence: skip the first number, or use it if it fits.

reach : List Nat → Nat → Bool
reach []       t = isZero t
reach (x ∷ xs) t with x ≤? t
... | yes _ = reach xs t || reach xs (t - x)
... | no  _ = reach xs t

sound : ∀ xs t → reach xs t ≡ true → Subset xs t
sound []       zero    _ = subset [] [] refl
sound []       (suc t) ()
sound (x ∷ xs) t e with x ≤? t
... | no  _ with sound xs t e
...   | subset S s p = subset S (skip s) p
sound (x ∷ xs) t e | yes q with ||-split (reach xs t) e
...   | inj₁ e′ with sound xs t e′
...     | subset S s p = subset S (skip s) p
sound (x ∷ xs) t e | yes q | inj₂ e′ with sound xs (t - x) e′
...     | subset S s p = subset (x ∷ S) (keep s) (trans (cong (x +_) p) (m+[n∸m] x t q))

complete : ∀ {S} xs → S ⊑ xs → reach xs (sum S) ≡ true
complete []       []       = refl
complete {S} (x ∷ xs) (skip s) with x ≤? sum S
... | yes _ = ||-left (reach xs (sum S - x)) (complete xs s)
... | no  _ = complete xs s
complete {x ∷ S} (x ∷ xs) (keep s) with x ≤? (x + sum S)
... | yes _ rewrite m+n∸m x (sum S) = ||-right (reach xs (x + sum S)) (complete xs s)
... | no ¬p = ⊥-elim (¬p (m≤m+n x (sum S)))

------------------------------------------------------------------------
-- The table

tab : ∀ {A : Set} → (Nat → A) → Nat → List A
tab g zero    = []
tab g (suc n) = g 0 ∷ tab (λ k → g (suc k)) n

index : List Bool → Nat → Bool
index []       k       = false
index (x ∷ xs) zero    = x
index (x ∷ xs) (suc k) = index xs k

index-tab : ∀ g n k → suc k ≤ n → index (tab g n) k ≡ g k
index-tab g (suc n) zero    _       = refl
index-tab g (suc n) (suc k) (s≤s p) = index-tab (λ j → g (suc j)) n k p

cell : Nat → List Bool → Nat → Bool
cell x prev t with x ≤? t
... | yes _ = index prev t || index prev (t - x)
... | no  _ = index prev t

-- Row xs T holds the cells for the targets 0, …, T.
row : List Nat → Nat → List Bool
row []       T = tab isZero (suc T)
row (x ∷ xs) T = tab (cell x (row xs T)) (suc T)

row-correct : ∀ xs T t → t ≤ T → index (row xs T) t ≡ reach xs t
row-correct []       T t p = index-tab isZero (suc T) t (s≤s p)
row-correct (x ∷ xs) T t p = trans (index-tab (cell x (row xs T)) (suc T) t (s≤s p)) cell-correct
  where
  cell-correct : cell x (row xs T) t ≡ reach (x ∷ xs) t
  cell-correct with x ≤? t
  ... | yes _ = cong₂ _||_ (row-correct xs T t p)
                           (row-correct xs T (t - x) (≤-trans (∸-≤ t x) p))
  ... | no  _ = row-correct xs T t p

subsetSum : List Nat → Nat → Bool
subsetSum xs t = index (row xs t) t

-- The table decides the problem: a true answer comes with a sublist, and
-- a false answer proves that none exists.
decide : ∀ xs t → Dec (Subset xs t)
decide xs t with subsetSum xs t in e
... | true  = yes (sound xs t (trans (sym (row-correct xs t t ≤-refl)) e))
... | false = no refute
  where
  refute : ¬ Subset xs t
  refute (subset S s p)
    with trans (sym (complete xs s)) (trans (cong (reach xs) p) (trans (sym (row-correct xs t t ≤-refl)) e))
  ... | ()

------------------------------------------------------------------------
-- Examples

numbers : List Nat
numbers = 3 ∷ 34 ∷ 4 ∷ 12 ∷ 5 ∷ 2 ∷ []

-- The reachable targets from 0 to 12: everything but 1.
reachable : row numbers 12 ≡
  true ∷ false ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ true ∷ []
reachable = refl

nine : subsetSum numbers 9 ≡ true
nine = refl

answer : ∀ {xs t} → Dec (Subset xs t) → Bool
answer (yes _) = true
answer (no  _) = false

found : ∀ {xs t} → Dec (Subset xs t) → List Nat
found (yes s) = Subset.chosen s
found (no _)  = []

refuted : ∀ {xs t} (d : Dec (Subset xs t)) → answer d ≡ false → ¬ Subset xs t
refuted (no n) refl = n

-- The sublist the decision procedure found for 9.
nine-from : found (decide numbers 9) ≡ 4 ∷ 5 ∷ []
nine-from = refl

-- 30 is out of reach: without 34, which is too large, the numbers sum to
-- only 26.
thirty : ¬ Subset numbers 30
thirty = refuted (decide numbers 30) refl
