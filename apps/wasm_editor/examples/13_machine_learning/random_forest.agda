module random_forest where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_; _<_; mod-helper)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Decision trees and a random forest of decision stumps.
--
-- Proved: prediction agrees with the path semantics of a tree, in both
-- directions; a prediction depends only on the features the tree tests;
-- the majority vote returns a label with the largest number of votes; and
-- the learned stump makes no more training errors than any candidate split.
-- The forest's answer therefore has the most votes among its trees.
--
-- Computed: the depth-two trees grown from bootstrap samples and feature
-- subsets chosen by a fixed linear congruential generator, the forest's
-- predictions, and that it classifies every training flower correctly.
-- Nothing is proved about accuracy on unseen data.

infixr 5 _∷_ _++_
infix  4 _≤_ _∈_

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

data Fin : Nat → Set where
  fzero : ∀ {n} → Fin (suc n)
  fsuc  : ∀ {n} → Fin n → Fin (suc n)

lookup : ∀ {A n} → Vec A n → Fin n → A
lookup (x ∷ xs) fzero    = x
lookup (x ∷ xs) (fsuc i) = lookup xs i

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

------------------------------------------------------------------------
-- Order on the naturals

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

-- The builtin comparison, so that comparing large values is one step.
-- It still unfolds like the recursive definition in the proofs below.
leq : Nat → Nat → Bool
leq m n = m < suc n

leq-true : ∀ m n → leq m n ≡ true → m ≤ n
leq-true zero    n       e = z≤n
leq-true (suc m) (suc n) e = s≤s (leq-true m n e)

leq-false : ∀ m n → leq m n ≡ false → n ≤ m
leq-false (suc m) zero    e = z≤n
leq-false (suc m) (suc n) e = s≤s (leq-false m n e)

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero    zero    e = refl
==-sound (suc m) (suc n) e = cong suc (==-sound m n e)

------------------------------------------------------------------------
-- Choosing the best of a list

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

-- The first element with the largest score.
most : ∀ {A : Set} → (A → Nat) → A → List A → A
most f a []       = a
most f a (c ∷ cs) = pick (leq (f c) (f a))
  where
    pick : Bool → _
    pick true  = most f a cs
    pick false = most f c cs

most-max : ∀ {A : Set} (f : A → Nat) a cs {c} → c ∈ a ∷ cs → f c ≤ f (most f a cs)
most-max f a []       here = ≤-refl
most-max f a (c ∷ cs) {x} m = go (leq (f c) (f a)) refl m
  where
    go : (b : Bool) → leq (f c) (f a) ≡ b → x ∈ a ∷ c ∷ cs → f x ≤ f (most f a (c ∷ cs))
    go true  e m rewrite e with m
    ... | here          = most-max f a cs here
    ... | there here    = ≤-trans (leq-true (f c) (f a) e) (most-max f a cs here)
    ... | there (there m) = most-max f a cs (there m)
    go false e m rewrite e with m
    ... | here          = ≤-trans (leq-false (f c) (f a) e) (most-max f c cs here)
    ... | there here    = most-max f c cs here
    ... | there (there m) = most-max f c cs (there m)

-- The first element with the smallest cost.
least : ∀ {A : Set} → (A → Nat) → A → List A → A
least f a []       = a
least f a (c ∷ cs) = pick (leq (f a) (f c))
  where
    pick : Bool → _
    pick true  = least f a cs
    pick false = least f c cs

least-min : ∀ {A : Set} (f : A → Nat) a cs {c} → c ∈ a ∷ cs → f (least f a cs) ≤ f c
least-min f a []       here = ≤-refl
least-min f a (c ∷ cs) {x} m = go (leq (f a) (f c)) refl m
  where
    go : (b : Bool) → leq (f a) (f c) ≡ b → x ∈ a ∷ c ∷ cs → f (least f a (c ∷ cs)) ≤ f x
    go true  e m rewrite e with m
    ... | here          = least-min f a cs here
    ... | there here    = ≤-trans (least-min f a cs here) (leq-true (f a) (f c) e)
    ... | there (there m) = least-min f a cs (there m)
    go false e m rewrite e with m
    ... | here          = ≤-trans (least-min f c cs here) (leq-false (f a) (f c) e)
    ... | there here    = least-min f c cs here
    ... | there (there m) = least-min f c cs (there m)

------------------------------------------------------------------------
-- Majority vote

Label : Set
Label = Nat

bump : Bool → Nat → Nat
bump true  n = suc n
bump false n = n

count : Label → List Label → Nat
count l []       = 0
count l (v ∷ vs) = bump (l == v) (count l vs)

-- The label with the most votes, the earliest among ties.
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
    ... | absent z = absent (trans (cong (λ b → bump b (count l vs)) e) z)
    ... | member m           = member (there m)

-- No label has more votes than the winner.
majority : ∀ l vs → count l vs ≤ count (vote vs) vs
majority l [] = z≤n
majority l (v ∷ vs) with absent-or-member l (v ∷ vs)
... | absent z rewrite z = z≤n
... | member m           = most-max (λ c → count c (v ∷ vs)) v vs m

------------------------------------------------------------------------
-- Decision trees

data Tree (d : Nat) : Set where
  leaf : Label → Tree d
  node : Fin d → Nat → Tree d → Tree d → Tree d

-- A node sends x left when its tested feature is at most the threshold.
predict : ∀ {d} → Tree d → Vec Nat d → Label
predict (leaf l)       x = l
predict (node i t l r) x = if leq (lookup x i) t then predict l x else predict r x

-- The path semantics: x reaches the leaf labelled l.
data _⊢_↝_ {d} : Tree d → Vec Nat d → Label → Set where
  stop  : ∀ {x l} → leaf l ⊢ x ↝ l
  left  : ∀ {i t l r x a} → leq (lookup x i) t ≡ true  → l ⊢ x ↝ a → node i t l r ⊢ x ↝ a
  right : ∀ {i t l r x a} → leq (lookup x i) t ≡ false → r ⊢ x ↝ a → node i t l r ⊢ x ↝ a

predict-path : ∀ {d} (t : Tree d) x → t ⊢ x ↝ predict t x
predict-path (leaf l)       x = stop
predict-path (node i t l r) x = go (leq (lookup x i) t) refl
  where
    go : (b : Bool) → leq (lookup x i) t ≡ b → node i t l r ⊢ x ↝ predict (node i t l r) x
    go true  e rewrite e = left e (predict-path l x)
    go false e rewrite e = right e (predict-path r x)

path-predict : ∀ {d} {t : Tree d} {x a} → t ⊢ x ↝ a → predict t x ≡ a
path-predict stop = refl
path-predict {t = node i t l r} {x} (left e p) rewrite e = path-predict p
path-predict {t = node i t l r} {x} (right e p) rewrite e = path-predict p

-- The features a tree tests.
features : ∀ {d} → Tree d → List (Fin d)
features (leaf l)       = []
features (node i t l r) = i ∷ features l ++ features r

data All {A : Set} (P : A → Set) : List A → Set where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

all-left : ∀ {A : Set} {P : A → Set} xs {ys} → All P (xs ++ ys) → All P xs
all-left []       _        = []
all-left (x ∷ xs) (p ∷ ps) = p ∷ all-left xs ps

all-right : ∀ {A : Set} {P : A → Set} xs {ys} → All P (xs ++ ys) → All P ys
all-right []       ps       = ps
all-right (x ∷ xs) (p ∷ ps) = all-right xs ps

-- Inputs that agree on the tested features get the same prediction.
irrelevant : ∀ {d} (t : Tree d) x y →
  All (λ i → lookup x i ≡ lookup y i) (features t) → predict t x ≡ predict t y
irrelevant (leaf l) x y _ = refl
irrelevant (node i t l r) x y (e ∷ es) rewrite e =
  go (leq (lookup y i) t)
  where
    go : (b : Bool) → (if b then predict l x else predict r x)
                    ≡ (if b then predict l y else predict r y)
    go true  = irrelevant l x y (all-left (features l) es)
    go false = irrelevant r x y (all-right (features l) es)

------------------------------------------------------------------------
-- Learning a stump

record Sample (d : Nat) : Set where
  constructor _↦_
  field
    point : Vec Nat d
    label : Label
open Sample using (point; label)

record Split (d : Nat) : Set where
  constructor split
  field
    feature   : Fin d
    threshold : Nat

errors : ∀ {d} → Tree d → List (Sample d) → Nat
errors t []             = 0
errors t ((x ↦ l) ∷ ss) = miss (predict t x == l) + errors t ss
  where
    miss : Bool → Nat
    miss true  = 0
    miss false = 1

-- The samples a split sends to one side: true for left, false for right.
side : ∀ {d} → Bool → Split d → List (Sample d) → List (Sample d)
side b s []             = []
side b s ((x ↦ l) ∷ ss) =
  if same (leq (lookup x (Split.feature s)) (Split.threshold s)) b
  then (x ↦ l) ∷ side b s ss else side b s ss
  where
    same : Bool → Bool → Bool
    same true  c = c
    same false c = if c then false else true

-- A split's leaves take the majority label of the samples on each side.
stump : ∀ {d} → List (Sample d) → Split d → Tree d
stump ss s@(split i t) =
  node i t (leaf (vote (map label (side true s ss)))) (leaf (vote (map label (side false s ss))))

-- Candidate splits: every listed feature at every sample's value.
candidates : ∀ {d} → List (Fin d) → List (Sample d) → List (Split d)
candidates []       ss = []
candidates (i ∷ is) ss = map (λ s → split i (lookup (point s) i)) ss ++ candidates is ss

learn : ∀ {d} → List (Fin d) → List (Sample d) → Tree d
learn is ss with candidates is ss
... | []     = leaf (vote (map label ss))
... | c ∷ cs = stump ss (least (λ s → errors (stump ss s) ss) c cs)

-- A tree of depth two: the root takes the best stump's split, and each
-- side is a stump learned from the samples that reach it.
learn₂ : ∀ {d} → List (Fin d) → List (Sample d) → Tree d
learn₂ is ss with candidates is ss
... | []     = leaf (vote (map label ss))
... | c ∷ cs with least (λ s → errors (stump ss s) ss) c cs
...   | s@(split i t) = node i t (learn is (side true s ss)) (learn is (side false s ss))

-- The learned stump is at least as good as every candidate on its samples.
learn-optimal : ∀ {d} (is : List (Fin d)) ss {s} → s ∈ candidates is ss →
  errors (learn is ss) ss ≤ errors (stump ss s) ss
learn-optimal is ss m with candidates is ss
... | c ∷ cs = least-min (λ s → errors (stump ss s) ss) c cs m

------------------------------------------------------------------------
-- A forest

Forest : Nat → Set
Forest d = List (Tree d)

classify : ∀ {d} → Forest d → Vec Nat d → Label
classify f x = vote (map (λ t → predict t x) f)

-- The forest's label has at least as many trees behind it as any other.
forest-majority : ∀ {d} (f : Forest d) x l →
  count l (map (λ t → predict t x) f) ≤ count (classify f x) (map (λ t → predict t x) f)
forest-majority f x l = majority l (map (λ t → predict t x) f)

-- A linear congruential generator chooses the bootstrap samples and
-- the features each tree may use.
next : Nat → Nat
next s = mod-helper 0 1023 (s * 389 + 97) 1023

_mod_ : Nat → Nat → Nat
n mod zero    = 0
n mod (suc m) = mod-helper 0 m n m

nth : ∀ {A : Set} → A → List A → Nat → A
nth a []       k       = a
nth a (x ∷ xs) zero    = x
nth a (x ∷ xs) (suc k) = nth a xs k

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (x ∷ xs) = suc (length xs)

-- Petal length and width in millimetres, and the species of iris:
-- 0 setosa, 1 versicolor, 2 virginica.
irises : List (Sample 2)
irises =
    (14 ∷ 2 ∷ []) ↦ 0 ∷ (13 ∷ 2 ∷ []) ↦ 0 ∷ (15 ∷ 3 ∷ []) ↦ 0 ∷ (17 ∷ 4 ∷ []) ↦ 0
  ∷ (47 ∷ 14 ∷ []) ↦ 1 ∷ (45 ∷ 15 ∷ []) ↦ 1 ∷ (40 ∷ 13 ∷ []) ↦ 1 ∷ (49 ∷ 15 ∷ []) ↦ 1
  ∷ (60 ∷ 25 ∷ []) ↦ 2 ∷ (51 ∷ 19 ∷ []) ↦ 2 ∷ (59 ∷ 21 ∷ []) ↦ 2 ∷ (56 ∷ 18 ∷ []) ↦ 2
  ∷ []

bootstrap : Nat → Nat → List (Sample 2)
bootstrap seed zero    = []
bootstrap seed (suc k) =
  nth ((0 ∷ 0 ∷ []) ↦ 0) irises (seed mod length irises) ∷ bootstrap (next seed) k

featureSet : Nat → List (Fin 2)
featureSet seed with seed mod 3
... | 0 = fzero ∷ []
... | 1 = fsuc fzero ∷ []
... | _ = fzero ∷ fsuc fzero ∷ []

grow : Nat → Nat → Forest 2
grow seed zero    = []
grow seed (suc k) =
  learn₂ (featureSet seed) (bootstrap (next seed) 6) ∷ grow (next (next seed)) k

-- Each tree learns from a bootstrap sample of six flowers, which keeps
-- the learning check within the playground's evaluation budget. The five
-- trees grown are written out once so that the checks below
-- classify with them rather than learning them again. The empty side of a
-- split gets the default label 0.
forest : Forest 2
forest =
    node w 4 (node w 2 (leaf 0) (leaf 0)) (node w 14 (leaf 1) (leaf 2))
  ∷ node w 4 (node w 4 (leaf 0) (leaf 0)) (node w 15 (leaf 1) (leaf 2))
  ∷ node l 15 (node l 13 (leaf 0) (leaf 0)) (node l 49 (leaf 1) (leaf 2))
  ∷ node w 15 (node w 4 (leaf 0) (leaf 1)) (node w 25 (leaf 2) (leaf 0))
  ∷ node w 4 (node w 4 (leaf 0) (leaf 0)) (node w 25 (leaf 2) (leaf 0))
  ∷ []
  where
    l w : Fin 2
    l = fzero
    w = fsuc fzero

grown : grow 7 5 ≡ forest
grown = refl

-- The trees disagree on a borderline flower; the majority decides.
votes : map (λ t → predict t (52 ∷ 15 ∷ [])) forest ≡ 2 ∷ 1 ∷ 2 ∷ 1 ∷ 2 ∷ []
votes = refl

decided : classify forest (52 ∷ 15 ∷ []) ≡ 2
decided = refl

-- The forest's answers on three new flowers.
answers : map (classify forest) ((16 ∷ 3 ∷ []) ∷ (46 ∷ 14 ∷ []) ∷ (58 ∷ 22 ∷ []) ∷ [])
        ≡ 0 ∷ 1 ∷ 2 ∷ []
answers = refl

-- The forest classifies every training flower by its species.
fits : map (λ s → classify forest (point s)) irises ≡ map label irises
fits = refl
