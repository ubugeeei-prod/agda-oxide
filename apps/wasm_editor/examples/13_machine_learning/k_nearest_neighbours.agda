module k_nearest_neighbours where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- k-nearest-neighbour classification. The training samples are sorted by
-- their squared Euclidean distance to the query, the first k are its
-- neighbours, and the neighbours' labels vote.
--
-- Proved, for every query, k and sample list: the neighbours and the other
-- samples together are a permutation of the samples; every neighbour is at
-- least as close as every other sample; there are exactly k neighbours when
-- there are at least k samples; and the answer is a label with the most
-- votes among the neighbours. Computed: the answers on a small data set.

infixr 5 _∷_ _++_
infix  4 _≤_ _∈_ _↭_
infix  0 if_then_else_

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true  then a else b = a
if false then a else b = b

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (x ∷ xs) = suc (length xs)

take drop : ∀ {A : Set} → Nat → List A → List A
take zero    xs       = []
take (suc k) []       = []
take (suc k) (x ∷ xs) = x ∷ take k xs
drop zero    xs       = xs
drop (suc k) []       = []
drop (suc k) (x ∷ xs) = drop k xs

take-drop : ∀ {A : Set} k (xs : List A) → take k xs ++ drop k xs ≡ xs
take-drop zero    xs       = refl
take-drop (suc k) []       = refl
take-drop (suc k) (x ∷ xs) = cong (x ∷_) (take-drop k xs)

------------------------------------------------------------------------
-- Order

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

leq : Nat → Nat → Bool
leq zero    n       = true
leq (suc m) zero    = false
leq (suc m) (suc n) = leq m n

leq-true : ∀ m n → leq m n ≡ true → m ≤ n
leq-true zero    n       e = z≤n
leq-true (suc m) (suc n) e = s≤s (leq-true m n e)

leq-false : ∀ m n → leq m n ≡ false → n ≤ m
leq-false (suc m) zero    e = z≤n
leq-false (suc m) (suc n) e = s≤s (leq-false m n e)

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero    zero    e = refl
==-sound (suc m) (suc n) e = cong suc (==-sound m n e)

data All {A : Set} (P : A → Set) : List A → Set where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

all-map : ∀ {A : Set} {P Q : A → Set} → (∀ {x} → P x → Q x) → ∀ {xs} → All P xs → All Q xs
all-map f []       = []
all-map f (p ∷ ps) = f p ∷ all-map f ps

all-right : ∀ {A : Set} {P : A → Set} xs {ys} → All P (xs ++ ys) → All P ys
all-right []       ps       = ps
all-right (x ∷ xs) (p ∷ ps) = all-right xs ps

------------------------------------------------------------------------
-- Sorting by a key

-- ys is xs with x inserted somewhere.
data Insert {A : Set} (x : A) : List A → List A → Set where
  here  : ∀ {xs} → Insert x xs (x ∷ xs)
  there : ∀ {y xs ys} → Insert x xs ys → Insert x (y ∷ xs) (y ∷ ys)

data _↭_ {A : Set} : List A → List A → Set where
  []  : [] ↭ []
  _∷_ : ∀ {x xs ys zs} → Insert x zs ys → xs ↭ zs → x ∷ xs ↭ ys

insert-length : ∀ {A : Set} {x : A} {xs ys} → Insert x xs ys → length ys ≡ suc (length xs)
insert-length here      = refl
insert-length (there i) = cong suc (insert-length i)

↭-length : ∀ {A : Set} {xs ys : List A} → xs ↭ ys → length xs ≡ length ys
↭-length []      = refl
↭-length (i ∷ p) = trans (cong suc (↭-length p)) (sym′ (insert-length i))
  where
    sym′ : ∀ {a b : Nat} → a ≡ b → b ≡ a
    sym′ refl = refl

module Sort {A : Set} (key : A → Nat) where

  insert : A → List A → List A
  insert x []       = x ∷ []
  insert x (y ∷ ys) = if leq (key x) (key y) then x ∷ y ∷ ys else y ∷ insert x ys

  sort : List A → List A
  sort []       = []
  sort (x ∷ xs) = insert x (sort xs)

  Below : Nat → List A → Set
  Below b = All (λ y → b ≤ key y)

  data Sorted : List A → Set where
    []  : Sorted []
    _∷_ : ∀ {x xs} → Below (key x) xs → Sorted xs → Sorted (x ∷ xs)

  insert-below : ∀ {b} x ys → b ≤ key x → Below b ys → Below b (insert x ys)
  insert-below x []       p q        = p ∷ []
  insert-below x (y ∷ ys) p (q ∷ qs) with leq (key x) (key y)
  ... | true  = p ∷ q ∷ qs
  ... | false = q ∷ insert-below x ys p qs

  insert-sorted : ∀ x ys → Sorted ys → Sorted (insert x ys)
  insert-sorted x []       []       = [] ∷ []
  insert-sorted x (y ∷ ys) (b ∷ s) = go (leq (key x) (key y)) refl
    where
      go : (c : Bool) → leq (key x) (key y) ≡ c → Sorted (insert x (y ∷ ys))
      go true  e rewrite e =
        (leq-true (key x) (key y) e ∷ all-map (≤-trans (leq-true (key x) (key y) e)) b) ∷ b ∷ s
      go false e rewrite e =
        insert-below x ys (leq-false (key x) (key y) e) b ∷ insert-sorted x ys s

  sorted : ∀ xs → Sorted (sort xs)
  sorted []       = []
  sorted (x ∷ xs) = insert-sorted x (sort xs) (sorted xs)

  inserts : ∀ x ys → Insert x ys (insert x ys)
  inserts x []       = here
  inserts x (y ∷ ys) with leq (key x) (key y)
  ... | true  = here
  ... | false = there (inserts x ys)

  permutes : ∀ xs → xs ↭ sort xs
  permutes []       = []
  permutes (x ∷ xs) = inserts x (sort xs) ∷ permutes xs

  -- In a sorted list, everything in front is at most everything behind.
  front-behind : ∀ xs ys → Sorted (xs ++ ys) → All (λ a → Below (key a) ys) xs
  front-behind []       ys s       = []
  front-behind (x ∷ xs) ys (b ∷ s) = all-right xs b ∷ front-behind xs ys s

------------------------------------------------------------------------
-- Majority vote

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

-- The first element with the largest score.
most : ∀ {A : Set} → (A → Nat) → A → List A → A
most f a []       = a
most f a (c ∷ cs) = if leq (f c) (f a) then most f a cs else most f c cs

most-max : ∀ {A : Set} (f : A → Nat) a cs {c} → c ∈ a ∷ cs → f c ≤ f (most f a cs)
most-max f a []       here = ≤-refl
most-max f a (c ∷ cs) {x} m = go (leq (f c) (f a)) refl m
  where
    go : (b : Bool) → leq (f c) (f a) ≡ b → x ∈ a ∷ c ∷ cs → f x ≤ f (most f a (c ∷ cs))
    go true  e m rewrite e with m
    ... | here            = most-max f a cs here
    ... | there here      = ≤-trans (leq-true (f c) (f a) e) (most-max f a cs here)
    ... | there (there m) = most-max f a cs (there m)
    go false e m rewrite e with m
    ... | here            = ≤-trans (leq-false (f c) (f a) e) (most-max f c cs here)
    ... | there here      = most-max f c cs here
    ... | there (there m) = most-max f c cs (there m)

Label : Set
Label = Nat

count : Label → List Label → Nat
count l []       = 0
count l (v ∷ vs) = if l == v then suc (count l vs) else count l vs

vote : List Label → Label
vote []       = 0
vote (v ∷ vs) = most (λ c → count c (v ∷ vs)) v vs

data Absent-or-member (l : Label) (vs : List Label) : Set where
  absent : count l vs ≡ 0 → Absent-or-member l vs
  member : l ∈ vs → Absent-or-member l vs

absent-or-member : ∀ l vs → Absent-or-member l vs
absent-or-member l []       = absent refl
absent-or-member l (v ∷ vs) = go (l == v) refl
  where
    go : (b : Bool) → (l == v) ≡ b → Absent-or-member l (v ∷ vs)
    go true  e rewrite ==-sound l v e = member here
    go false e with absent-or-member l vs
    ... | absent z = absent (trans (cong (λ b → if b then suc (count l vs) else count l vs) e) z)
    ... | member m = member (there m)

majority : ∀ l vs → count l vs ≤ count (vote vs) vs
majority l [] = z≤n
majority l (v ∷ vs) with absent-or-member l (v ∷ vs)
... | absent z rewrite z = z≤n
... | member m           = most-max (λ c → count c (v ∷ vs)) v vs m

------------------------------------------------------------------------
-- The classifier

record Sample (d : Nat) : Set where
  constructor _↦_
  field
    point : Vec Nat d
    label : Label
open Sample using (point; label)

-- Squared Euclidean distance; |a − b| is (a ∸ b) + (b ∸ a) on naturals.
distance : ∀ {d} → Vec Nat d → Vec Nat d → Nat
distance []       []       = 0
distance (a ∷ u) (b ∷ v) = let δ = (a - b) + (b - a) in δ * δ + distance u v

module _ {d : Nat} (q : Vec Nat d) where
  open Sort (λ (s : Sample d) → distance q (point s))
    using (sort; Sorted; sorted; permutes; front-behind)

  neighbours others : Nat → List (Sample d) → List (Sample d)
  neighbours k ss = take k (sort ss)
  others     k ss = drop k (sort ss)

  classify : Nat → List (Sample d) → Label
  classify k ss = vote (map label (neighbours k ss))

  -- The neighbours and the others are the samples, rearranged.
  rearranged : ∀ k ss → ss ↭ neighbours k ss ++ others k ss
  rearranged k ss rewrite take-drop k (sort ss) = permutes ss

  -- No other sample is closer to q than a neighbour.
  closest : ∀ k ss →
    All (λ a → All (λ b → distance q (point a) ≤ distance q (point b)) (others k ss))
        (neighbours k ss)
  closest k ss = front-behind (take k (sort ss)) (drop k (sort ss)) sorted′
    where
      sorted′ : Sorted (take k (sort ss) ++ drop k (sort ss))
      sorted′ rewrite take-drop k (sort ss) = sorted ss

  -- There are k neighbours when there are at least k samples.
  exactly : ∀ k ss → k ≤ length ss → length (neighbours k ss) ≡ k
  exactly k ss k≤n = go k (sort ss) (≤-cast k≤n (↭-length (permutes ss)))
    where
      ≤-cast : ∀ {a b c} → a ≤ b → b ≡ c → a ≤ c
      ≤-cast p refl = p
      go : ∀ k (xs : List (Sample d)) → k ≤ length xs → length (take k xs) ≡ k
      go zero    xs       _       = refl
      go (suc k) (x ∷ xs) (s≤s p) = cong suc (go k xs p)

  -- The answer has the most votes among the neighbours.
  most-votes : ∀ k ss l →
    count l (map label (neighbours k ss)) ≤ count (classify k ss) (map label (neighbours k ss))
  most-votes k ss l = majority l (map label (neighbours k ss))

------------------------------------------------------------------------
-- A small data set: 0 for apples and 1 for pears, by sweetness and
-- crunchiness.

fruit : List (Sample 2)
fruit =
    (8 ∷ 7 ∷ []) ↦ 0 ∷ (9 ∷ 8 ∷ []) ↦ 0 ∷ (7 ∷ 9 ∷ []) ↦ 0 ∷ (8 ∷ 9 ∷ []) ↦ 0
  ∷ (4 ∷ 3 ∷ []) ↦ 1 ∷ (3 ∷ 4 ∷ []) ↦ 1 ∷ (5 ∷ 2 ∷ []) ↦ 1 ∷ (6 ∷ 5 ∷ []) ↦ 1
  ∷ []

query : Vec Nat 2
query = 6 ∷ 6 ∷ []

nearest : neighbours query 3 fruit ≡ (6 ∷ 5 ∷ []) ↦ 1 ∷ (8 ∷ 7 ∷ []) ↦ 0 ∷ (7 ∷ 9 ∷ []) ↦ 0 ∷ []
nearest = refl

answer : classify query 3 fruit ≡ 0
answer = refl

-- With one neighbour the closest pear decides.
one : classify query 1 fruit ≡ 1
one = refl

answers : map (λ p → classify p 3 fruit) ((9 ∷ 9 ∷ []) ∷ (2 ∷ 3 ∷ []) ∷ (5 ∷ 5 ∷ []) ∷ [])
        ≡ 0 ∷ 1 ∷ 1 ∷ []
answers = refl
