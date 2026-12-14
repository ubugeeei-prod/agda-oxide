module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Three sorting algorithms on lists of naturals: insertion sort, merge
-- sort, and quicksort. Each is proved to return a sorted permutation of
-- its input, and since a sorted permutation is unique, all three agree.

------------------------------------------------------------------------
-- Equality and arithmetic

data ⊥ : Set where

⊥-elim : {A : Set} → ⊥ → A
⊥-elim ()

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

infixr 5 _++_
infix  4 _≤_ _<_

_++_ : List Nat → List Nat → List Nat
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : List Nat → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

------------------------------------------------------------------------
-- Order

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

-- Comparison is total: one of the two orders always holds.
data Order (m n : Nat) : Set where
  le : m ≤ n → Order m n
  ge : n ≤ m → Order m n

compare : ∀ m n → Order m n
compare zero    n       = le z≤n
compare (suc m) zero    = ge z≤n
compare (suc m) (suc n) with compare m n
... | le p = le (s≤s p)
... | ge p = ge (s≤s p)

-- Trichotomy, used to compare the heads of two sorted lists.
data Tri (m n : Nat) : Set where
  lt : m < n → Tri m n
  eq : m ≡ n → Tri m n
  gt : n < m → Tri m n

tri : ∀ m n → Tri m n
tri zero    zero    = eq refl
tri zero    (suc n) = lt (s≤s z≤n)
tri (suc m) zero    = gt (s≤s z≤n)
tri (suc m) (suc n) with tri m n
... | lt p = lt (s≤s p)
... | eq p = eq (cong suc p)
... | gt p = gt (s≤s p)

------------------------------------------------------------------------
-- Sorted lists and permutations

-- Every element of a list satisfies P.
data All (P : Nat → Set) : List Nat → Set where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

All-++ : ∀ {P xs ys} → All P xs → All P ys → All P (xs ++ ys)
All-++ []       qs = qs
All-++ (p ∷ ps) qs = p ∷ All-++ ps qs

-- A list is sorted when each element is a lower bound of the rest.
data Sorted : List Nat → Set where
  []  : Sorted []
  _∷_ : ∀ {x xs} → All (x ≤_) xs → Sorted xs → Sorted (x ∷ xs)

-- A smaller bound is still a bound.
weaken : ∀ {x y ys} → x ≤ y → All (y ≤_) ys → All (x ≤_) ys
weaken p []       = []
weaken p (q ∷ qs) = ≤-trans p q ∷ weaken p qs

-- Two lists are permutations of each other when every value occurs in
-- them equally often. `tick b` adds one exactly when b is true.
tick : Bool → Nat → Nat
tick true  n = suc n
tick false n = n

count : Nat → List Nat → Nat
count n []       = 0
count n (x ∷ xs) = tick (n == x) (count n xs)

infix 4 _≈_
_≈_ : List Nat → List Nat → Set
xs ≈ ys = ∀ n → count n xs ≡ count n ys

tick-+ : ∀ b m k → tick b m + k ≡ tick b (m + k)
tick-+ true  m k = refl
tick-+ false m k = refl

+-tick : ∀ b m k → m + tick b k ≡ tick b (m + k)
+-tick true  m k = +-suc m k
+-tick false m k = refl

tick-comm : ∀ a b k → tick a (tick b k) ≡ tick b (tick a k)
tick-comm true  true  k = refl
tick-comm true  false k = refl
tick-comm false true  k = refl
tick-comm false false k = refl

tick-injective : ∀ b {m k} → tick b m ≡ tick b k → m ≡ k
tick-injective true  refl = refl
tick-injective false p    = p

count-++ : ∀ n xs ys → count n (xs ++ ys) ≡ count n xs + count n ys
count-++ n []       ys = refl
count-++ n (x ∷ xs) ys =
  trans (cong (tick (n == x)) (count-++ n xs ys)) (sym (tick-+ (n == x) _ _))

------------------------------------------------------------------------
-- Insertion sort

insert : Nat → List Nat → List Nat
insert x []       = x ∷ []
insert x (y ∷ ys) with compare x y
... | le _ = x ∷ y ∷ ys
... | ge _ = y ∷ insert x ys

insertionSort : List Nat → List Nat
insertionSort []       = []
insertionSort (x ∷ xs) = insert x (insertionSort xs)

insert-all : ∀ {P} x ys → P x → All P ys → All P (insert x ys)
insert-all x []       px []       = px ∷ []
insert-all x (y ∷ ys) px (py ∷ ps) with compare x y
... | le _ = px ∷ py ∷ ps
... | ge _ = py ∷ insert-all x ys px ps

insert-sorted : ∀ x ys → Sorted ys → Sorted (insert x ys)
insert-sorted x []       []      = [] ∷ []
insert-sorted x (y ∷ ys) (b ∷ s) with compare x y
... | le p = (p ∷ weaken p b) ∷ b ∷ s
... | ge p = insert-all x ys p b ∷ insert-sorted x ys s

insert-count : ∀ n x ys → count n (insert x ys) ≡ tick (n == x) (count n ys)
insert-count n x []       = refl
insert-count n x (y ∷ ys) with compare x y
... | le _ = refl
... | ge _ = trans (cong (tick (n == y)) (insert-count n x ys)) (tick-comm (n == y) (n == x) _)

insertionSort-sorted : ∀ xs → Sorted (insertionSort xs)
insertionSort-sorted []       = []
insertionSort-sorted (x ∷ xs) = insert-sorted x (insertionSort xs) (insertionSort-sorted xs)

insertionSort-perm : ∀ xs → insertionSort xs ≈ xs
insertionSort-perm []       n = refl
insertionSort-perm (x ∷ xs) n =
  trans (insert-count n x (insertionSort xs)) (cong (tick (n == x)) (insertionSort-perm xs n))

------------------------------------------------------------------------
-- Merge sort

-- `merge′ x xs ys` merges x ∷ xs with ys. Splitting the head off keeps
-- every recursive call on a structurally smaller argument.
merge  : List Nat → List Nat → List Nat
merge′ : Nat → List Nat → List Nat → List Nat

merge []       ys = ys
merge (x ∷ xs) ys = merge′ x xs ys

merge′ x xs []       = x ∷ xs
merge′ x xs (y ∷ ys) with compare x y
... | le _ = x ∷ merge xs (y ∷ ys)
... | ge _ = y ∷ merge′ x xs ys

merge-all  : ∀ {P} xs ys → All P xs → All P ys → All P (merge xs ys)
merge′-all : ∀ {P} x xs ys → P x → All P xs → All P ys → All P (merge′ x xs ys)

merge-all []       ys []        qs = qs
merge-all (x ∷ xs) ys (px ∷ ps) qs = merge′-all x xs ys px ps qs

merge′-all x xs []       px ps []        = px ∷ ps
merge′-all x xs (y ∷ ys) px ps (py ∷ qs) with compare x y
... | le _ = px ∷ merge-all xs (y ∷ ys) ps (py ∷ qs)
... | ge _ = py ∷ merge′-all x xs ys px ps qs

merge-sorted  : ∀ xs ys → Sorted xs → Sorted ys → Sorted (merge xs ys)
merge′-sorted : ∀ x xs ys → Sorted (x ∷ xs) → Sorted ys → Sorted (merge′ x xs ys)

merge-sorted []       ys []  t = t
merge-sorted (x ∷ xs) ys s   t = merge′-sorted x xs ys s t

merge′-sorted x xs []       s         []        = s
merge′-sorted x xs (y ∷ ys) (bx ∷ sx) (by ∷ sy) with compare x y
... | le p = merge-all xs (y ∷ ys) bx (p ∷ weaken p by) ∷ merge-sorted xs (y ∷ ys) sx (by ∷ sy)
... | ge p = merge′-all x xs ys p (weaken p bx) by ∷ merge′-sorted x xs ys (bx ∷ sx) sy

merge-count  : ∀ n xs ys → count n (merge xs ys) ≡ count n xs + count n ys
merge′-count : ∀ n x xs ys → count n (merge′ x xs ys) ≡ count n (x ∷ xs) + count n ys

merge-count n []       ys = refl
merge-count n (x ∷ xs) ys = merge′-count n x xs ys

merge′-count n x xs []       = sym (+-identityʳ _)
merge′-count n x xs (y ∷ ys) with compare x y
... | le _ = trans (cong (tick (n == x)) (merge-count n xs (y ∷ ys))) (sym (tick-+ (n == x) _ _))
... | ge _ = trans (cong (tick (n == y)) (merge′-count n x xs ys)) (sym (+-tick (n == y) _ _))

-- The input is first spread over a Braun tree, in which the two subtrees
-- of every node differ in size by at most one. Pushing a value swaps the
-- subtrees, so the tree stays balanced and the recursion is structural.
data Tree : Set where
  leaf : Tree
  node : Tree → Nat → Tree → Tree

push : Nat → Tree → Tree
push x leaf         = node leaf x leaf
push x (node l y r) = node (push y r) x l

braun : List Nat → Tree
braun []       = leaf
braun (x ∷ xs) = push x (braun xs)

-- Sorting a node merges its sorted halves: O(n log n) comparisons.
sortTree : Tree → List Nat
sortTree leaf         = []
sortTree (node l x r) = insert x (merge (sortTree l) (sortTree r))

mergeSort : List Nat → List Nat
mergeSort xs = sortTree (braun xs)

countT : Nat → Tree → Nat
countT n leaf         = 0
countT n (node l x r) = tick (n == x) (countT n l + countT n r)

push-count : ∀ n x t → countT n (push x t) ≡ tick (n == x) (countT n t)
push-count n x leaf         = refl
push-count n x (node l y r) =
  cong (tick (n == x))
    (trans (cong (_+ countT n l) (push-count n y r))
      (trans (tick-+ (n == y) _ _) (cong (tick (n == y)) (+-comm (countT n r) (countT n l)))))

braun-count : ∀ n xs → countT n (braun xs) ≡ count n xs
braun-count n []       = refl
braun-count n (x ∷ xs) = trans (push-count n x (braun xs)) (cong (tick (n == x)) (braun-count n xs))

sortTree-count : ∀ n t → count n (sortTree t) ≡ countT n t
sortTree-count n leaf         = refl
sortTree-count n (node l x r) =
  trans (insert-count n x (merge (sortTree l) (sortTree r)))
    (cong (tick (n == x))
      (trans (merge-count n (sortTree l) (sortTree r))
        (cong₂ _+_ (sortTree-count n l) (sortTree-count n r))))

sortTree-sorted : ∀ t → Sorted (sortTree t)
sortTree-sorted leaf         = []
sortTree-sorted (node l x r) =
  insert-sorted x _ (merge-sorted _ _ (sortTree-sorted l) (sortTree-sorted r))

mergeSort-sorted : ∀ xs → Sorted (mergeSort xs)
mergeSort-sorted xs = sortTree-sorted (braun xs)

mergeSort-perm : ∀ xs → mergeSort xs ≈ xs
mergeSort-perm xs n = trans (sortTree-count n (braun xs)) (braun-count n xs)

------------------------------------------------------------------------
-- Quicksort, by well-founded recursion on the length

-- Every natural number is accessible: there is no infinite descent.
data Acc (n : Nat) : Set where
  acc : (∀ {m} → m < n → Acc m) → Acc n

<-wf : ∀ n → Acc n
<-wf n = acc (go n)
  where
    go : ∀ n {m} → m < n → Acc m
    go (suc n) (s≤s m≤n) = acc (λ k<m → go n (≤-trans k<m m≤n))

-- The elements at most the pivot, and the elements at least the pivot.
lows highs : Nat → List Nat → List Nat
lows p []       = []
lows p (x ∷ xs) with compare x p
... | le _ = x ∷ lows p xs
... | ge _ = lows p xs
highs p []       = []
highs p (x ∷ xs) with compare x p
... | le _ = highs p xs
... | ge _ = x ∷ highs p xs

lows-length : ∀ p xs → length (lows p xs) ≤ length xs
lows-length p []       = z≤n
lows-length p (x ∷ xs) with compare x p
... | le _ = s≤s (lows-length p xs)
... | ge _ = ≤-step (lows-length p xs)

highs-length : ∀ p xs → length (highs p xs) ≤ length xs
highs-length p []       = z≤n
highs-length p (x ∷ xs) with compare x p
... | le _ = ≤-step (highs-length p xs)
... | ge _ = s≤s (highs-length p xs)

-- Both parts are strictly shorter than the list with the pivot, so the
-- accessibility proof shrinks on each recursive call.
quicksort′ : (xs : List Nat) → Acc (length xs) → List Nat
quicksort′ []       _        = []
quicksort′ (p ∷ xs) (acc rs) =
  quicksort′ (lows p xs) (rs (s≤s (lows-length p xs)))
  ++ p ∷ quicksort′ (highs p xs) (rs (s≤s (highs-length p xs)))

quicksort : List Nat → List Nat
quicksort xs = quicksort′ xs (<-wf (length xs))

lows-bound : ∀ p xs → All (_≤ p) (lows p xs)
lows-bound p []       = []
lows-bound p (x ∷ xs) with compare x p
... | le q = q ∷ lows-bound p xs
... | ge _ = lows-bound p xs

highs-bound : ∀ p xs → All (p ≤_) (highs p xs)
highs-bound p []       = []
highs-bound p (x ∷ xs) with compare x p
... | le _ = highs-bound p xs
... | ge q = q ∷ highs-bound p xs

lows-all : ∀ {P} p xs → All P xs → All P (lows p xs)
lows-all p []       []        = []
lows-all p (x ∷ xs) (px ∷ ps) with compare x p
... | le _ = px ∷ lows-all p xs ps
... | ge _ = lows-all p xs ps

highs-all : ∀ {P} p xs → All P xs → All P (highs p xs)
highs-all p []       []        = []
highs-all p (x ∷ xs) (px ∷ ps) with compare x p
... | le _ = highs-all p xs ps
... | ge _ = px ∷ highs-all p xs ps

partition-count : ∀ n p xs → count n (lows p xs) + count n (highs p xs) ≡ count n xs
partition-count n p []       = refl
partition-count n p (x ∷ xs) with compare x p
... | le _ = trans (tick-+ (n == x) _ _) (cong (tick (n == x)) (partition-count n p xs))
... | ge _ = trans (+-tick (n == x) _ _) (cong (tick (n == x)) (partition-count n p xs))

quicksort-all : ∀ {P} xs a → All P xs → All P (quicksort′ xs a)
quicksort-all []       _        []        = []
quicksort-all (p ∷ xs) (acc rs) (pp ∷ ps) =
  All-++ (quicksort-all (lows p xs) _ (lows-all p xs ps))
         (pp ∷ quicksort-all (highs p xs) _ (highs-all p xs ps))

-- Sorted pieces around a pivot form a sorted list.
sorted-around : ∀ {p xs ys} → Sorted xs → All (_≤ p) xs → Sorted (p ∷ ys) → Sorted (xs ++ p ∷ ys)
sorted-around []        []         t           = t
sorted-around (bx ∷ sx) (x≤p ∷ ls) (bp ∷ sys) =
  All-++ bx (x≤p ∷ weaken x≤p bp) ∷ sorted-around sx ls (bp ∷ sys)

quicksort-sorted′ : ∀ xs a → Sorted (quicksort′ xs a)
quicksort-sorted′ []       _        = []
quicksort-sorted′ (p ∷ xs) (acc rs) =
  sorted-around (quicksort-sorted′ (lows p xs) _)
    (quicksort-all (lows p xs) _ (lows-bound p xs))
    (quicksort-all (highs p xs) _ (highs-bound p xs) ∷ quicksort-sorted′ (highs p xs) _)

quicksort-count : ∀ n xs a → count n (quicksort′ xs a) ≡ count n xs
quicksort-count n []       _        = refl
quicksort-count n (p ∷ xs) (acc rs) =
  trans (count-++ n (quicksort′ (lows p xs) _) (p ∷ quicksort′ (highs p xs) _))
    (trans (cong₂ _+_ (quicksort-count n (lows p xs) _)
                      (cong (tick (n == p)) (quicksort-count n (highs p xs) _)))
      (trans (+-tick (n == p) _ _) (cong (tick (n == p)) (partition-count n p xs))))

quicksort-sorted : ∀ xs → Sorted (quicksort xs)
quicksort-sorted xs = quicksort-sorted′ xs _

quicksort-perm : ∀ xs → quicksort xs ≈ xs
quicksort-perm xs n = quicksort-count n xs _

------------------------------------------------------------------------
-- A sorted permutation is unique, so the three algorithms agree

==-refl : ∀ n → (n == n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

<-== : ∀ {m n} → m < n → (m == n) ≡ false
<-== {zero}  (s≤s z≤n) = refl
<-== {suc m} (s≤s p)   = <-== p

count-head : ∀ x xs → count x (x ∷ xs) ≡ suc (count x xs)
count-head x xs = cong (λ b → tick b (count x xs)) (==-refl x)

-- A value below every element does not occur.
count-below : ∀ {x y} zs → x < y → All (y ≤_) zs → count x zs ≡ 0
count-below []       x<y []        = refl
count-below {x} (z ∷ zs) x<y (y≤z ∷ b) =
  trans (cong (λ c → tick c (count x zs)) (<-== (≤-trans x<y y≤z))) (count-below zs x<y b)

suc≢0 : ∀ {n} → suc n ≡ 0 → ⊥
suc≢0 ()

-- If x is the head of a sorted list but below the head y of another,
-- then x occurs in one and not the other.
head-differs : ∀ {x y xs ys} → x < y → Sorted (y ∷ ys) → x ∷ xs ≈ y ∷ ys → ⊥
head-differs {x} {y} {xs} {ys} x<y (b ∷ _) same =
  suc≢0 (trans (sym (count-head x xs))
           (trans (same x) (count-below (y ∷ ys) x<y (≤-refl ∷ b))))

unique : ∀ xs ys → Sorted xs → Sorted ys → xs ≈ ys → xs ≡ ys
unique []       []       _        _        _    = refl
unique []       (y ∷ ys) _        _        same =
  ⊥-elim (suc≢0 (trans (sym (count-head y ys)) (sym (same y))))
unique (x ∷ xs) []       _        _        same =
  ⊥-elim (suc≢0 (trans (sym (count-head x xs)) (same x)))
unique (x ∷ xs) (y ∷ ys) (bx ∷ sx) (by ∷ sy) same with tri x y
... | lt x<y = ⊥-elim (head-differs {xs = xs} {ys = ys} x<y (by ∷ sy) same)
... | gt y<x = ⊥-elim (head-differs {xs = ys} {ys = xs} y<x (bx ∷ sx) (λ n → sym (same n)))
... | eq refl =
  cong (x ∷_) (unique xs ys sx sy (λ n → tick-injective (n == x) (same n)))

≈-trans : ∀ {xs ys zs} → xs ≈ ys → ys ≈ zs → xs ≈ zs
≈-trans p q n = trans (p n) (q n)

≈-sym : ∀ {xs ys} → xs ≈ ys → ys ≈ xs
≈-sym p n = sym (p n)

merge≡insertion : ∀ xs → mergeSort xs ≡ insertionSort xs
merge≡insertion xs =
  unique (mergeSort xs) (insertionSort xs) (mergeSort-sorted xs) (insertionSort-sorted xs)
    (≈-trans {mergeSort xs} {xs} {insertionSort xs} (mergeSort-perm xs)
      (≈-sym {insertionSort xs} {xs} (insertionSort-perm xs)))

quick≡insertion : ∀ xs → quicksort xs ≡ insertionSort xs
quick≡insertion xs =
  unique (quicksort xs) (insertionSort xs) (quicksort-sorted xs) (insertionSort-sorted xs)
    (≈-trans {quicksort xs} {xs} {insertionSort xs} (quicksort-perm xs)
      (≈-sym {insertionSort xs} {xs} (insertionSort-perm xs)))

------------------------------------------------------------------------
-- The functions compute on closed input

digits : List Nat
digits = 3 ∷ 1 ∷ 4 ∷ 1 ∷ 5 ∷ 9 ∷ 2 ∷ 6 ∷ []

by-insertion : insertionSort digits ≡ 1 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 9 ∷ []
by-insertion = refl

by-merging : mergeSort digits ≡ 1 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 9 ∷ []
by-merging = refl

by-partition : quicksort digits ≡ 1 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 9 ∷ []
by-partition = refl
