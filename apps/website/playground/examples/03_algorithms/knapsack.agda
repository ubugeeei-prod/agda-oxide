module knapsack where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The 0/1 knapsack problem: choose items, each at most once, to maximise
-- their total value within a weight capacity. The specification is the
-- exhaustive one: every sublist of the items is a choice. The optimum is
-- first written as a recurrence over the items, which is proved to bound
-- the value of every choice that fits and to be reached by one. A
-- bottom-up table then computes one row per item, one cell per capacity
-- from 0 to W, and is proved to hold the optimum in every cell.

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

infix 4 _≤_ _⊑_
infix 3 ¬_

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- Order on the naturals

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

≤-reflexive : ∀ {m n} → m ≡ n → m ≤ n
≤-reflexive refl = ≤-refl

m≤m+n : ∀ m n → m ≤ m + n
m≤m+n zero    n = z≤n
m≤m+n (suc m) n = s≤s (m≤m+n m n)

+-mono-r : ∀ k {a b} → a ≤ b → k + a ≤ k + b
+-mono-r zero    p = p
+-mono-r (suc k) p = s≤s (+-mono-r k p)

∸-≤ : ∀ m n → m - n ≤ m
∸-≤ m       zero    = ≤-refl
∸-≤ zero    (suc n) = z≤n
∸-≤ (suc m) (suc n) = ≤-trans (∸-≤ m n) (≤-step m)
  where
  ≤-step : ∀ k → k ≤ suc k
  ≤-step zero    = z≤n
  ≤-step (suc k) = s≤s (≤-step k)

-- A choice of weight w + s fits in W exactly when w fits and s fits in
-- what is left.
split : ∀ w {s W} → w + s ≤ W → s ≤ W - w
split zero    p       = p
split (suc w) (s≤s p) = split w p

join : ∀ w {s W} → w ≤ W → s ≤ W - w → w + s ≤ W
join zero    _       q = q
join (suc w) (s≤s p) q = s≤s (join w p q)

max : Nat → Nat → Nat
max zero    n       = n
max (suc m) zero    = suc m
max (suc m) (suc n) = suc (max m n)

max-l : ∀ m n → m ≤ max m n
max-l zero    n       = z≤n
max-l (suc m) zero    = ≤-refl
max-l (suc m) (suc n) = s≤s (max-l m n)

max-r : ∀ m n → n ≤ max m n
max-r zero    n       = ≤-refl
max-r (suc m) zero    = z≤n
max-r (suc m) (suc n) = s≤s (max-r m n)

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

-- The maximum is one of its arguments.
max-sel : ∀ m n → (max m n ≡ m) ⊎ (max m n ≡ n)
max-sel zero    n       = inj₂ refl
max-sel (suc m) zero    = inj₁ refl
max-sel (suc m) (suc n) with max-sel m n
... | inj₁ p = inj₁ (cong suc p)
... | inj₂ p = inj₂ (cong suc p)

------------------------------------------------------------------------
-- Items, choices and the optimum

record Item : Set where
  constructor item
  field
    weight value : Nat

open Item using (weight; value)

-- A choice is a sublist of the items: each item is kept or skipped.
data _⊑_ : List Item → List Item → Set where
  []   : [] ⊑ []
  keep : ∀ {i S is} → S ⊑ is → i ∷ S ⊑ i ∷ is
  skip : ∀ {i S is} → S ⊑ is → S ⊑ i ∷ is

wt val : List Item → Nat
wt  []       = 0
wt  (i ∷ is) = weight i + wt is
val []       = 0
val (i ∷ is) = value i + val is

-- The best value with capacity W: skip the first item, or take it if it
-- fits and fill the rest of the capacity.
best : List Item → Nat → Nat
best []       W = 0
best (i ∷ is) W with weight i ≤? W
... | yes _ = max (best is W) (value i + best is (W - weight i))
... | no  _ = best is W

-- No choice that fits is worth more than `best`.
optimal : ∀ is W {S} → S ⊑ is → wt S ≤ W → val S ≤ best is W
optimal []       W []       f = z≤n
optimal (i ∷ is) W (skip s) f with weight i ≤? W
... | yes _ = ≤-trans (optimal is W s f) (max-l _ _)
... | no  _ = optimal is W s f
optimal (i ∷ is) W (keep s) f with weight i ≤? W
... | yes _ = ≤-trans (+-mono-r (value i) (optimal is (W - weight i) s (split (weight i) f)))
                      (max-r _ _)
... | no ¬p = ⊥-elim (¬p (≤-trans (m≤m+n (weight i) _) f))

-- Some choice that fits is worth exactly `best`. The value is an index of
-- the record, so that `with` can see it in the goal.
record Witness (is : List Item) (W b : Nat) : Set where
  constructor witness
  field
    choice : List Item
    chosen : choice ⊑ is
    fits   : wt choice ≤ W
    worth  : val choice ≡ b

achieved : ∀ is W → Witness is W (best is W)
achieved []       W = witness [] [] z≤n refl
achieved (i ∷ is) W with weight i ≤? W
... | no _ with achieved is W
...   | witness S s f v = witness S (skip s) f v
achieved (i ∷ is) W | yes p with max-sel (best is W) (value i + best is (W - weight i))
...   | inj₁ e with achieved is W
...     | witness S s f v = witness S (skip s) f (trans v (sym e))
achieved (i ∷ is) W | yes p | inj₂ e with achieved is (W - weight i)
...     | witness S s f v =
          witness (i ∷ S) (keep s) (join (weight i) p f) (trans (cong (value i +_) v) (sym e))

------------------------------------------------------------------------
-- The bottom-up table

-- `tab g n` is the row g 0, …, g (n - 1).
tab : (Nat → Nat) → Nat → List Nat
tab g zero    = []
tab g (suc n) = g 0 ∷ tab (λ k → g (suc k)) n

index : List Nat → Nat → Nat
index []       k       = 0
index (x ∷ xs) zero    = x
index (x ∷ xs) (suc k) = index xs k

index-tab : ∀ g n k → suc k ≤ n → index (tab g n) k ≡ g k
index-tab g (suc n) zero    _       = refl
index-tab g (suc n) (suc k) (s≤s p) = index-tab (λ j → g (suc j)) n k p

-- One cell of the next row, read from the previous row.
cell : Item → List Nat → Nat → Nat
cell i prev c with weight i ≤? c
... | yes _ = max (index prev c) (value i + index prev (c - weight i))
... | no  _ = index prev c

-- The rows for capacities 0, …, W, from the last item to the first.
row : List Item → Nat → List Nat
row []       W = tab (λ _ → 0) (suc W)
row (i ∷ is) W = tab (cell i (row is W)) (suc W)

knapsack : List Item → Nat → Nat
knapsack is W = index (row is W) W

-- Every cell of the table holds the optimum for its capacity.
row-correct : ∀ is W c → c ≤ W → index (row is W) c ≡ best is c
row-correct []       W c p = index-tab (λ _ → 0) (suc W) c (s≤s p)
row-correct (i ∷ is) W c p =
  trans (index-tab (cell i (row is W)) (suc W) c (s≤s p)) cell-correct
  where
  cell-correct : cell i (row is W) c ≡ best (i ∷ is) c
  cell-correct with weight i ≤? c
  ... | yes _ = cong₂ max (row-correct is W c p)
                          (cong (value i +_)
                                (row-correct is W (c - weight i) (≤-trans (∸-≤ c (weight i)) p)))
  ... | no  _ = row-correct is W c p

knapsack-correct : ∀ is W → knapsack is W ≡ best is W
knapsack-correct is W = row-correct is W W ≤-refl

-- The table's answer bounds every choice that fits and is reached by one.
knapsack-optimal : ∀ is W {S} → S ⊑ is → wt S ≤ W → val S ≤ knapsack is W
knapsack-optimal is W s f = ≤-trans (optimal is W s f) (≤-reflexive (sym (knapsack-correct is W)))

------------------------------------------------------------------------
-- Example

-- Weights 1, 3, 4, 5 with values 1, 4, 5, 7 and capacity 7: the items of
-- weight 3 and 4 are worth 9, more than the 8 of the greedy choice by
-- value density, the items of weight 1 and 5.
items : List Item
items = item 1 1 ∷ item 3 4 ∷ item 4 5 ∷ item 5 7 ∷ []

table : row items 7 ≡ 0 ∷ 1 ∷ 1 ∷ 4 ∷ 5 ∷ 7 ∷ 8 ∷ 9 ∷ []
table = refl

nine : knapsack items 7 ≡ 9
nine = refl

best-choice : Witness.choice (achieved items 7) ≡ item 3 4 ∷ item 4 5 ∷ []
best-choice = refl
