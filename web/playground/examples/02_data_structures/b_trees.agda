module b_trees where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- B-trees of order 3, also called 2-3 trees: every node holds one or two
-- keys and two or three children. Both invariants live in the type. The
-- index n is the height, so every leaf lies at the same depth, and the
-- bounds l and u say that every key lies strictly between them, so an
-- in-order traversal is strictly increasing. Insertion splits a full
-- node and passes the middle key up; the tree grows only at the root.
--
-- Proved: insertion's in-order traversal equals inserting into the sorted
-- list of keys; the traversal of every tree is strictly sorted; and search
-- answers true exactly for the keys in the traversal. Computed: a tree
-- built from ten keys.

infixr 5 _++_
infixr 2 _×_
infixr 1 _⊎_
infix  4 _≤_ _<_ _<ᴮ_ _∈_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

_++_ : List Nat → List Nat → List Nat
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-assoc : ∀ xs ys zs → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

------------------------------------------------------------------------
-- Order

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

<-trans : ∀ {a b c} → a < b → b < c → a < c
<-trans p (s≤s q) = ≤-trans p (≤-step q)

<-irrefl : ∀ {n} → n < n → ⊥
<-irrefl {suc n} (s≤s p) = <-irrefl p

<-asym : ∀ {m n} → m < n → n < m → ⊥
<-asym p q = <-irrefl (<-trans p q)

data Tri (m n : Nat) : Set where
  lt : m < n → Tri m n
  eq : m ≡ n → Tri m n
  gt : n < m → Tri m n

compare : ∀ m n → Tri m n
compare zero    zero    = eq refl
compare zero    (suc n) = lt (s≤s z≤n)
compare (suc m) zero    = gt (s≤s z≤n)
compare (suc m) (suc n) with compare m n
... | lt p = lt (s≤s p)
... | eq p = eq (cong suc p)
... | gt p = gt (s≤s p)

-- Keys extended with bottom and top, for the bounds of a subtree.
data Bound : Set where
  bot : Bound
  val : Nat → Bound
  top : Bound

_<ᴮ_ : Bound → Bound → Set
bot   <ᴮ bot   = ⊥
bot   <ᴮ val _ = ⊤
bot   <ᴮ top   = ⊤
val _ <ᴮ bot   = ⊥
val m <ᴮ val n = m < n
val _ <ᴮ top   = ⊤
top   <ᴮ _     = ⊥

<ᴮ-trans : ∀ {a b c} → a <ᴮ b → b <ᴮ c → a <ᴮ c
<ᴮ-trans {bot}   {bot}   () q
<ᴮ-trans {bot}   {val _} {bot}   p ()
<ᴮ-trans {bot}   {val _} {val _} p q = tt
<ᴮ-trans {bot}   {val _} {top}   p q = tt
<ᴮ-trans {bot}   {top}           p ()
<ᴮ-trans {val _} {bot}   () q
<ᴮ-trans {val _} {val _} {bot}   p ()
<ᴮ-trans {val _} {val _} {val _} p q = <-trans p q
<ᴮ-trans {val _} {val _} {top}   p q = tt
<ᴮ-trans {val _} {top}           p ()
<ᴮ-trans {top}                   () q

------------------------------------------------------------------------
-- 2-3 trees of height n with keys strictly between l and u

data Tree (l u : Bound) : Nat → Set where
  leaf  : l <ᴮ u → Tree l u zero
  node2 : ∀ {n} k → Tree l (val k) n → Tree (val k) u n → Tree l u (suc n)
  node3 : ∀ {n} k₁ k₂ → Tree l (val k₁) n → Tree (val k₁) (val k₂) n →
          Tree (val k₂) u n → Tree l u (suc n)

-- Inserting into a subtree either keeps its height or splits it into two
-- trees of that height around a middle key, which the parent absorbs.
data Ins (l u : Bound) (n : Nat) : Set where
  keep  : Tree l u n → Ins l u n
  split : ∀ k → Tree l (val k) n → Tree (val k) u n → Ins l u n

ins : ∀ {l u n} x → l <ᴮ val x → val x <ᴮ u → Tree l u n → Ins l u n
ins x p q (leaf _) = split x (leaf p) (leaf q)
ins x p q (node2 k a b) with compare x k
... | lt x<k with ins x p x<k a
...   | keep a'        = keep (node2 k a' b)
...   | split j a₁ a₂  = keep (node3 j k a₁ a₂ b)
ins x p q (node2 k a b) | eq _ = keep (node2 k a b)
ins x p q (node2 k a b) | gt k<x with ins x k<x q b
...   | keep b'        = keep (node2 k a b')
...   | split j b₁ b₂  = keep (node3 k j a b₁ b₂)
ins x p q (node3 k₁ k₂ a b c) with compare x k₁
... | lt x<k₁ with ins x p x<k₁ a
...   | keep a'        = keep (node3 k₁ k₂ a' b c)
...   | split j a₁ a₂  = split k₁ (node2 j a₁ a₂) (node2 k₂ b c)
ins x p q (node3 k₁ k₂ a b c) | eq _ = keep (node3 k₁ k₂ a b c)
ins x p q (node3 k₁ k₂ a b c) | gt k₁<x with compare x k₂
...   | lt x<k₂ with ins x k₁<x x<k₂ b
...     | keep b'       = keep (node3 k₁ k₂ a b' c)
...     | split j b₁ b₂ = split j (node2 k₁ a b₁) (node2 k₂ b₂ c)
ins x p q (node3 k₁ k₂ a b c) | gt k₁<x | eq _ = keep (node3 k₁ k₂ a b c)
ins x p q (node3 k₁ k₂ a b c) | gt k₁<x | gt k₂<x with ins x k₂<x q c
...     | keep c'       = keep (node3 k₁ k₂ a b c')
...     | split j c₁ c₂ = split k₂ (node2 k₁ a b) (node2 j c₁ c₂)

-- A whole B-tree: some height, unbounded keys.
data BTree : Set where
  tree : ∀ n → Tree bot top n → BTree

empty : BTree
empty = tree zero (leaf tt)

insert : Nat → BTree → BTree
insert x (tree n t) with ins x tt tt t
... | keep t'      = tree n t'
... | split k a b  = tree (suc n) (node2 k a b)

member : ∀ {l u n} → Nat → Tree l u n → Bool
member x (leaf _) = false
member x (node2 k a b) with compare x k
... | lt _ = member x a
... | eq _ = true
... | gt _ = member x b
member x (node3 k₁ k₂ a b c) with compare x k₁
... | lt _ = member x a
... | eq _ = true
... | gt _ with compare x k₂
...   | lt _ = member x b
...   | eq _ = true
...   | gt _ = member x c

------------------------------------------------------------------------
-- In-order traversal, sorted between the bounds

flatten : ∀ {l u n} → Tree l u n → List Nat
flatten (leaf _)            = []
flatten (node2 k a b)       = flatten a ++ k ∷ flatten b
flatten (node3 k₁ k₂ a b c) = flatten a ++ k₁ ∷ (flatten b ++ k₂ ∷ flatten c)

flattenI : ∀ {l u n} → Ins l u n → List Nat
flattenI (keep t)      = flatten t
flattenI (split k a b) = flatten a ++ k ∷ flatten b

data SortedIn (l u : Bound) : List Nat → Set where
  nil  : l <ᴮ u → SortedIn l u []
  cons : ∀ {x xs} → l <ᴮ val x → SortedIn (val x) u xs → SortedIn l u (x ∷ xs)

sorted-bound : ∀ {l u xs} → SortedIn l u xs → l <ᴮ u
sorted-bound (nil p)    = p
sorted-bound (cons p s) = <ᴮ-trans p (sorted-bound s)

join : ∀ {l u k xs ys} → SortedIn l (val k) xs → SortedIn (val k) u ys →
       SortedIn l u (xs ++ k ∷ ys)
join (nil p)    s = cons p s
join (cons p r) s = cons p (join r s)

flatten-sorted : ∀ {l u n} (t : Tree l u n) → SortedIn l u (flatten t)
flatten-sorted (leaf p)            = nil p
flatten-sorted (node2 k a b)       = join (flatten-sorted a) (flatten-sorted b)
flatten-sorted (node3 k₁ k₂ a b c) =
  join (flatten-sorted a) (join (flatten-sorted b) (flatten-sorted c))

------------------------------------------------------------------------
-- The list model: insertion into a strictly sorted list

insertL : Nat → List Nat → List Nat
insertL x []       = x ∷ []
insertL x (y ∷ ys) with compare x y
... | lt _ = x ∷ y ∷ ys
... | eq _ = y ∷ ys
... | gt _ = y ∷ insertL x ys

-- A key below k is inserted before k.
before : ∀ {x k} ys → x < k → ∀ xs → insertL x (xs ++ k ∷ ys) ≡ insertL x xs ++ k ∷ ys
before {x} {k} ys x<k [] with compare x k
... | lt _ = refl
... | eq refl = ⊥-elim (<-irrefl x<k)
... | gt k<x = ⊥-elim (<-asym x<k k<x)
before {x} ys x<k (y ∷ xs) with compare x y
... | lt _ = refl
... | eq _ = refl
... | gt _ = cong (y ∷_) (before ys x<k xs)

-- A key above k passes the sorted keys below k.
after : ∀ {l x k xs} ys → SortedIn l (val k) xs → k < x →
        insertL x (xs ++ k ∷ ys) ≡ xs ++ k ∷ insertL x ys
after {x = x} {k} ys (nil _) k<x with compare x k
... | gt _ = refl
... | lt x<k = ⊥-elim (<-asym x<k k<x)
... | eq refl = ⊥-elim (<-irrefl k<x)
after {x = x} {k} ys (cons {y} _ s) k<x with compare x y
... | gt _ = cong (y ∷_) (after ys s k<x)
... | lt x<y = ⊥-elim (<-asym x<y (<-trans (sorted-bound s) k<x))
... | eq refl = ⊥-elim (<-irrefl (<-trans (sorted-bound s) k<x))

-- A key already present leaves the list unchanged.
present : ∀ {l k xs} ys → SortedIn l (val k) xs → insertL k (xs ++ k ∷ ys) ≡ xs ++ k ∷ ys
present {k = k} ys (nil _) with compare k k
... | eq _ = refl
... | lt p = ⊥-elim (<-irrefl p)
... | gt p = ⊥-elim (<-irrefl p)
present {k = k} ys (cons {y} _ s) with compare k y
... | gt _ = cong (y ∷_) (present ys s)
... | lt k<y = ⊥-elim (<-asym k<y (sorted-bound s))
... | eq refl = ⊥-elim (<-irrefl (sorted-bound s))

------------------------------------------------------------------------
-- Insertion agrees with the list model

ins-flatten : ∀ {l u n} x (p : l <ᴮ val x) (q : val x <ᴮ u) (t : Tree l u n) →
              flattenI (ins x p q t) ≡ insertL x (flatten t)
ins-flatten x p q (leaf _) = refl
ins-flatten x p q (node2 k a b) with compare x k
... | lt x<k with ins x p x<k a | ins-flatten x p x<k a
...   | keep a' | e =
  trans (cong (_++ k ∷ flatten b) e) (sym (before (flatten b) x<k (flatten a)))
...   | split j a₁ a₂ | e =
  trans (sym (++-assoc (flatten a₁) (j ∷ flatten a₂) (k ∷ flatten b)))
        (trans (cong (_++ k ∷ flatten b) e) (sym (before (flatten b) x<k (flatten a))))
ins-flatten x p q (node2 k a b) | eq refl = sym (present (flatten b) (flatten-sorted a))
ins-flatten x p q (node2 k a b) | gt k<x with ins x k<x q b | ins-flatten x k<x q b
...   | keep b' | e =
  trans (cong (λ z → flatten a ++ k ∷ z) e)
        (sym (after (flatten b) (flatten-sorted a) k<x))
...   | split j b₁ b₂ | e =
  trans (cong (λ z → flatten a ++ k ∷ z) e)
        (sym (after (flatten b) (flatten-sorted a) k<x))
ins-flatten x p q (node3 k₁ k₂ a b c) with compare x k₁
... | lt x<k₁ with ins x p x<k₁ a | ins-flatten x p x<k₁ a
...   | keep a' | e =
  trans (cong (_++ k₁ ∷ (flatten b ++ k₂ ∷ flatten c)) e)
        (sym (before (flatten b ++ k₂ ∷ flatten c) x<k₁ (flatten a)))
...   | split j a₁ a₂ | e =
  trans (cong (_++ k₁ ∷ (flatten b ++ k₂ ∷ flatten c)) e)
        (sym (before (flatten b ++ k₂ ∷ flatten c) x<k₁ (flatten a)))
ins-flatten x p q (node3 k₁ k₂ a b c) | eq refl =
  sym (present (flatten b ++ k₂ ∷ flatten c) (flatten-sorted a))
ins-flatten x p q (node3 k₁ k₂ a b c) | gt k₁<x with compare x k₂
... | lt x<k₂ with ins x k₁<x x<k₂ b | ins-flatten x k₁<x x<k₂ b
...   | keep b' | e =
  trans (cong (λ z → flatten a ++ k₁ ∷ (z ++ k₂ ∷ flatten c)) e)
        (sym (middle x<k₂))
  where
  middle : x < k₂ → insertL x (flatten a ++ k₁ ∷ (flatten b ++ k₂ ∷ flatten c)) ≡
                    flatten a ++ k₁ ∷ (insertL x (flatten b) ++ k₂ ∷ flatten c)
  middle x<k₂ =
    trans (after (flatten b ++ k₂ ∷ flatten c) (flatten-sorted a) k₁<x)
          (cong (λ z → flatten a ++ k₁ ∷ z) (before (flatten c) x<k₂ (flatten b)))
...   | split j b₁ b₂ | e =
  trans (++-assoc (flatten a) (k₁ ∷ flatten b₁) (j ∷ (flatten b₂ ++ k₂ ∷ flatten c)))
  (trans (cong (λ z → flatten a ++ k₁ ∷ z)
               (sym (++-assoc (flatten b₁) (j ∷ flatten b₂) (k₂ ∷ flatten c))))
  (trans (cong (λ z → flatten a ++ k₁ ∷ (z ++ k₂ ∷ flatten c)) e)
         (sym (trans (after (flatten b ++ k₂ ∷ flatten c) (flatten-sorted a) k₁<x)
                     (cong (λ z → flatten a ++ k₁ ∷ z)
                           (before (flatten c) x<k₂ (flatten b)))))))
ins-flatten x p q (node3 k₁ k₂ a b c) | gt k₁<x | eq refl =
  sym (trans (after (flatten b ++ x ∷ flatten c) (flatten-sorted a) k₁<x)
             (cong (λ z → flatten a ++ k₁ ∷ z) (present (flatten c) (flatten-sorted b))))
ins-flatten x p q (node3 k₁ k₂ a b c) | gt k₁<x | gt k₂<x
  with ins x k₂<x q c | ins-flatten x k₂<x q c
...   | keep c' | e =
  trans (cong (λ z → flatten a ++ k₁ ∷ (flatten b ++ k₂ ∷ z)) e) (sym right)
  where
  right : insertL x (flatten a ++ k₁ ∷ (flatten b ++ k₂ ∷ flatten c)) ≡
          flatten a ++ k₁ ∷ (flatten b ++ k₂ ∷ insertL x (flatten c))
  right = trans (after (flatten b ++ k₂ ∷ flatten c) (flatten-sorted a) k₁<x)
                (cong (λ z → flatten a ++ k₁ ∷ z)
                      (after (flatten c) (flatten-sorted b) k₂<x))
...   | split j c₁ c₂ | e =
  trans (++-assoc (flatten a) (k₁ ∷ flatten b) (k₂ ∷ (flatten c₁ ++ j ∷ flatten c₂)))
  (trans (cong (λ z → flatten a ++ k₁ ∷ (flatten b ++ k₂ ∷ z)) e)
         (sym (trans (after (flatten b ++ k₂ ∷ flatten c) (flatten-sorted a) k₁<x)
                     (cong (λ z → flatten a ++ k₁ ∷ z)
                           (after (flatten c) (flatten-sorted b) k₂<x)))))

keys : BTree → List Nat
keys (tree _ t) = flatten t

-- Insertion into a B-tree is insertion into its sorted list of keys.
insert-keys : ∀ x t → keys (insert x t) ≡ insertL x (keys t)
insert-keys x (tree n t) with ins x tt tt t | ins-flatten x tt tt t
... | keep t'     | e = e
... | split k a b | e = e

keys-sorted : ∀ t → SortedIn bot top (keys t)
keys-sorted (tree _ t) = flatten-sorted t

------------------------------------------------------------------------
-- Search is sound and complete

data _∈_ (x : Nat) : List Nat → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

∈-++ˡ : ∀ {x xs ys} → x ∈ xs → x ∈ xs ++ ys
∈-++ˡ here      = here
∈-++ˡ (there m) = there (∈-++ˡ m)

∈-++ʳ : ∀ {x} xs {ys} → x ∈ ys → x ∈ xs ++ ys
∈-++ʳ []       m = m
∈-++ʳ (_ ∷ xs) m = there (∈-++ʳ xs m)

∈-split : ∀ {x} xs {ys} → x ∈ xs ++ ys → x ∈ xs ⊎ x ∈ ys
∈-split []       m         = inj₂ m
∈-split (_ ∷ xs) here      = inj₁ here
∈-split (_ ∷ xs) (there m) with ∈-split xs m
... | inj₁ n = inj₁ (there n)
... | inj₂ n = inj₂ n

∈-bound : ∀ {l u x xs} → SortedIn l u xs → x ∈ xs → (l <ᴮ val x) × (val x <ᴮ u)
∈-bound (cons p s) here      = p , sorted-bound s
∈-bound (cons p s) (there m) with ∈-bound s m
... | q , r = <ᴮ-trans p q , r

fst : ∀ {A B : Set} → A × B → A
fst (a , _) = a

below : ∀ {l k x n} (t : Tree l (val k) n) → x ∈ flatten t → x < k
below t m with ∈-bound (flatten-sorted t) m
... | _ , r = r

above : ∀ {k u x n} (t : Tree (val k) u n) → x ∈ flatten t → k < x
above t m with ∈-bound (flatten-sorted t) m
... | q , _ = q

member-sound : ∀ {l u n} x (t : Tree l u n) → member x t ≡ true → x ∈ flatten t
member-sound x (leaf _) ()
member-sound x (node2 k a b) e with compare x k
... | lt _    = ∈-++ˡ (member-sound x a e)
... | eq refl = ∈-++ʳ (flatten a) here
... | gt _    = ∈-++ʳ (flatten a) (there (member-sound x b e))
member-sound x (node3 k₁ k₂ a b c) e with compare x k₁
... | lt _    = ∈-++ˡ (member-sound x a e)
... | eq refl = ∈-++ʳ (flatten a) here
... | gt _ with compare x k₂
...   | lt _    = ∈-++ʳ (flatten a) (there (∈-++ˡ (member-sound x b e)))
...   | eq refl = ∈-++ʳ (flatten a) (there (∈-++ʳ (flatten b) here))
...   | gt _    = ∈-++ʳ (flatten a)
                    (there (∈-++ʳ (flatten b) (there (member-sound x c e))))

member-complete : ∀ {l u n} x (t : Tree l u n) → x ∈ flatten t → member x t ≡ true
member-complete x (leaf _) ()
member-complete x (node2 k a b) m with compare x k | ∈-split (flatten a) m
... | lt _   | inj₁ m'         = member-complete x a m'
... | lt x<k | inj₂ here       = ⊥-elim (<-irrefl x<k)
... | lt x<k | inj₂ (there m') = ⊥-elim (<-asym x<k (above b m'))
... | eq _   | _               = refl
... | gt k<x | inj₁ m'         = ⊥-elim (<-asym k<x (below a m'))
... | gt k<x | inj₂ here       = ⊥-elim (<-irrefl k<x)
... | gt _   | inj₂ (there m') = member-complete x b m'
member-complete x (node3 k₁ k₂ a b c) m with compare x k₁ | ∈-split (flatten a) m
... | lt _    | inj₁ m'         = member-complete x a m'
... | lt x<k₁ | inj₂ here       = ⊥-elim (<-irrefl x<k₁)
... | lt x<k₁ | inj₂ (there m') =
  ⊥-elim (<-asym x<k₁ (fst (∈-bound (join (flatten-sorted b) (flatten-sorted c)) m')))
... | eq _    | _               = refl
... | gt k₁<x | inj₁ m'         = ⊥-elim (<-asym k₁<x (below a m'))
... | gt k₁<x | inj₂ here       = ⊥-elim (<-irrefl k₁<x)
... | gt k₁<x | inj₂ (there m') with compare x k₂ | ∈-split (flatten b) m'
...   | lt _    | inj₁ m''         = member-complete x b m''
...   | lt x<k₂ | inj₂ here        = ⊥-elim (<-irrefl x<k₂)
...   | lt x<k₂ | inj₂ (there m'') = ⊥-elim (<-asym x<k₂ (above c m''))
...   | eq _    | _                = refl
...   | gt k₂<x | inj₁ m''         = ⊥-elim (<-asym k₂<x (below b m''))
...   | gt k₂<x | inj₂ here        = ⊥-elim (<-irrefl k₂<x)
...   | gt _    | inj₂ (there m'') = member-complete x c m''

------------------------------------------------------------------------
-- Computed

fromList : List Nat → BTree
fromList []       = empty
fromList (x ∷ xs) = insert x (fromList xs)

height : BTree → Nat
height (tree n _) = n

sample : BTree
sample = fromList (5 ∷ 2 ∷ 8 ∷ 1 ∷ 9 ∷ 3 ∷ 7 ∷ 4 ∷ 6 ∷ 0 ∷ [])

sample-keys : keys sample ≡ 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ 9 ∷ []
sample-keys = refl

sample-height : height sample ≡ 3
sample-height = refl

search : Nat → BTree → Bool
search x (tree _ t) = member x t

search-computed : search 7 sample ≡ true
search-computed = refl

search-miss : search 11 sample ≡ false
search-miss = refl
