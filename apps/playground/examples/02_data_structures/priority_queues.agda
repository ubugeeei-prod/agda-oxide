module priority_queues where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A priority queue as a leftist heap: a binary tree whose keys never
-- decrease along a path, and whose right spines are short because every
-- node keeps its shorter (lower-ranked) child on the right.
--
-- Proved: merge, insert and delete-min preserve heap order; the minimum
-- is a lower bound of every key; and, against a multiset model given by
-- occurrence counts, merge adds counts, insert adds one occurrence and
-- delete-min removes one occurrence of the minimum. Heapsort is therefore
-- proved to return a sorted permutation of its input. The leftist rank
-- invariant only bounds the cost and is not proved.

infixr 2 _×_
infixr 1 _⊎_
infix  4 _≤_ _≤ᴴ_ _≤ʰ_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true  then x else y = x
if false then x else y = y

------------------------------------------------------------------------
-- Arithmetic

+-zero : ∀ n → n + 0 ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

-- e + (a + (b + c)) regrouped as (e + (a + b)) + c.
regroup₁ : ∀ e a b c → e + (a + (b + c)) ≡ (e + (a + b)) + c
regroup₁ e a b c =
  trans (cong (e +_) (sym (+-assoc a b c))) (sym (+-assoc e (a + b) c))

-- e + (a + (b + c)) regrouped as b + (e + (a + c)).
regroup₂ : ∀ e a b c → e + (a + (b + c)) ≡ b + (e + (a + c))
regroup₂ e a b c =
  trans (sym (+-assoc e a (b + c)))
  (trans (sym (+-assoc (e + a) b c))
  (trans (cong (_+ c) (+-comm (e + a) b))
  (trans (+-assoc b (e + a) c)
         (cong (b +_) (+-assoc e a c)))))

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero    = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

leq : Nat → Nat → Bool
leq zero    n       = true
leq (suc m) zero    = false
leq (suc m) (suc n) = leq m n

leq-cases : ∀ m n → (leq m n ≡ true × m ≤ n) ⊎ (leq m n ≡ false × n ≤ m)
leq-cases zero    n       = inj₁ (refl , z≤n)
leq-cases (suc m) zero    = inj₂ (refl , z≤n)
leq-cases (suc m) (suc n) with leq-cases m n
... | inj₁ (e , p) = inj₁ (e , s≤s p)
... | inj₂ (e , p) = inj₂ (e , s≤s p)

leq-true : ∀ m n → leq m n ≡ true → m ≤ n
leq-true m n e with leq-cases m n
... | inj₁ (_ , p) = p
... | inj₂ (f , _) = absurd (trans (sym e) f)
  where
  absurd : true ≡ false → m ≤ n
  absurd ()

leq-false : ∀ m n → leq m n ≡ false → n ≤ m
leq-false m n e with leq-cases m n
... | inj₂ (_ , p) = p
... | inj₁ (f , _) = absurd (trans (sym f) e)
  where
  absurd : true ≡ false → n ≤ m
  absurd ()

-- Reason about a conditional by its two branches.
if-elim : ∀ {A : Set} (P : A → Set) b {x y : A} →
          (b ≡ true → P x) → (b ≡ false → P y) → P (if b then x else y)
if-elim P true  t f = t refl
if-elim P false t f = f refl

------------------------------------------------------------------------
-- Leftist heaps

data Heap : Set where
  leaf : Heap
  node : (rank key : Nat) → Heap → Heap → Heap

rank : Heap → Nat
rank leaf           = 0
rank (node r _ _ _) = r

-- Put the higher-ranked child on the left.
makeT : Nat → Heap → Heap → Heap
makeT x a b = if leq (rank b) (rank a) then node (suc (rank b)) x a b
                                       else node (suc (rank a)) x b a

merge : Heap → Heap → Heap
merge leaf h = h
merge h@(node _ _ _ _) leaf = h
merge h₁@(node _ x l₁ r₁) h₂@(node _ y l₂ r₂) =
  if leq x y then makeT x l₁ (merge r₁ h₂) else makeT y l₂ (merge h₁ r₂)

singleton : Nat → Heap
singleton x = node 1 x leaf leaf

insert : Nat → Heap → Heap
insert x h = merge (singleton x) h

findMin : Heap → Maybe Nat
findMin leaf           = nothing
findMin (node _ x _ _) = just x

deleteMin : Heap → Heap
deleteMin leaf           = leaf
deleteMin (node _ _ l r) = merge l r

------------------------------------------------------------------------
-- Heap order

-- A bound below the root, which heap order extends to the whole heap.
_≤ᴴ_ : Nat → Heap → Set
b ≤ᴴ leaf           = ⊤
b ≤ᴴ node _ x _ _ = b ≤ x

data Ordered : Heap → Set where
  leaf : Ordered leaf
  node : ∀ {k x l r} → x ≤ᴴ l → x ≤ᴴ r → Ordered l → Ordered r →
         Ordered (node k x l r)

makeT-bound : ∀ {b} x l r → b ≤ x → b ≤ᴴ makeT x l r
makeT-bound x l r p with leq (rank r) (rank l)
... | true  = p
... | false = p

makeT-ordered : ∀ x l r → x ≤ᴴ l → x ≤ᴴ r → Ordered l → Ordered r →
                Ordered (makeT x l r)
makeT-ordered x l r p q ol or with leq (rank r) (rank l)
... | true  = node p q ol or
... | false = node q p or ol

merge-bound : ∀ {b} h₁ h₂ → b ≤ᴴ h₁ → b ≤ᴴ h₂ → b ≤ᴴ merge h₁ h₂
merge-bound leaf h₂ p q = q
merge-bound (node _ _ _ _) leaf p q = p
merge-bound {b} (node k x l₁ r₁) (node j y l₂ r₂) p q =
  if-elim (b ≤ᴴ_) (leq x y)
    (λ _ → makeT-bound x l₁ (merge r₁ (node j y l₂ r₂)) p)
    (λ _ → makeT-bound y l₂ (merge (node k x l₁ r₁) r₂) q)

-- A bound of the root bounds every key.
weaken : ∀ {a b} h → a ≤ b → b ≤ᴴ h → a ≤ᴴ h
weaken leaf           p q = tt
weaken (node _ _ _ _) p q = ≤-trans p q

merge-ordered : ∀ h₁ h₂ → Ordered h₁ → Ordered h₂ → Ordered (merge h₁ h₂)
merge-ordered leaf h₂ o₁ o₂ = o₂
merge-ordered (node _ _ _ _) leaf o₁ o₂ = o₁
merge-ordered h₁@(node k x l₁ r₁) h₂@(node j y l₂ r₂)
              o₁@(node p₁ q₁ ol₁ or₁) o₂@(node p₂ q₂ ol₂ or₂) =
  if-elim Ordered (leq x y)
    (λ e → makeT-ordered x l₁ (merge r₁ h₂) p₁
             (merge-bound r₁ h₂ q₁ (leq-true x y e)) ol₁
             (merge-ordered r₁ h₂ or₁ o₂))
    (λ e → makeT-ordered y l₂ (merge h₁ r₂) p₂
             (merge-bound h₁ r₂ (leq-false x y e) q₂) ol₂
             (merge-ordered h₁ r₂ o₁ or₂))

insert-ordered : ∀ x h → Ordered h → Ordered (insert x h)
insert-ordered x h o = merge-ordered (singleton x) h (node tt tt leaf leaf) o

deleteMin-ordered : ∀ h → Ordered h → Ordered (deleteMin h)
deleteMin-ordered leaf           o                = leaf
deleteMin-ordered (node _ _ l r) (node _ _ ol or) = merge-ordered l r ol or

------------------------------------------------------------------------
-- The multiset model: occurrence counts

one : Nat → Nat → Nat
one n x = if n == x then 1 else 0

count : Nat → Heap → Nat
count n leaf           = 0
count n (node _ x l r) = one n x + (count n l + count n r)

makeT-count : ∀ n x l r → count n (makeT x l r) ≡ one n x + (count n l + count n r)
makeT-count n x l r with leq (rank r) (rank l)
... | true  = refl
... | false = cong (one n x +_) (+-comm (count n r) (count n l))

merge-count : ∀ n h₁ h₂ → count n (merge h₁ h₂) ≡ count n h₁ + count n h₂
merge-count n leaf h₂ = refl
merge-count n h₁@(node _ _ _ _) leaf = sym (+-zero (count n h₁))
merge-count n h₁@(node k x l₁ r₁) h₂@(node j y l₂ r₂) =
  if-elim (λ h → count n h ≡ count n h₁ + count n h₂) (leq x y)
    (λ _ → trans (makeT-count n x l₁ (merge r₁ h₂))
           (trans (cong (λ m → one n x + (count n l₁ + m)) (merge-count n r₁ h₂))
                  (regroup₁ (one n x) (count n l₁) (count n r₁) (count n h₂))))
    (λ _ → trans (makeT-count n y l₂ (merge h₁ r₂))
           (trans (cong (λ m → one n y + (count n l₂ + m)) (merge-count n h₁ r₂))
                  (regroup₂ (one n y) (count n l₂) (count n h₁) (count n r₂))))

insert-count : ∀ n x h → count n (insert x h) ≡ one n x + count n h
insert-count n x h =
  trans (merge-count n (singleton x) h) (cong (_+ count n h) (+-zero (one n x)))

-- Deleting the minimum m removes exactly one occurrence of m.
deleteMin-count : ∀ n h m → findMin h ≡ just m →
                  one n m + count n (deleteMin h) ≡ count n h
deleteMin-count n (node _ x l r) .x refl = cong (one n x +_) (merge-count n l r)

-- The minimum bounds every key, through heap order.
data _∈ᴴ_ (n : Nat) : Heap → Set where
  root  : ∀ {k l r} → n ∈ᴴ node k n l r
  left  : ∀ {k x l r} → n ∈ᴴ l → n ∈ᴴ node k x l r
  right : ∀ {k x l r} → n ∈ᴴ r → n ∈ᴴ node k x l r

bound-all : ∀ {b n} h → Ordered h → b ≤ᴴ h → n ∈ᴴ h → b ≤ n
bound-all (node _ x l r) o                p root      = p
bound-all (node _ x l r) (node pl pr ol or) p (left m)  =
  bound-all l ol (weaken l p pl) m
bound-all (node _ x l r) (node pl pr ol or) p (right m) =
  bound-all r or (weaken r p pr) m

findMin-least : ∀ h m n → Ordered h → findMin h ≡ just m → n ∈ᴴ h → m ≤ n
findMin-least (node k x l r) .x n o refl i = bound-all (node k x l r) o (≤-refl x) i
findMin-least leaf m n o () i

------------------------------------------------------------------------
-- Heapsort

size : Heap → Nat
size leaf           = 0
size (node _ _ l r) = suc (size l + size r)

size-makeT : ∀ x l r → size (makeT x l r) ≡ suc (size l + size r)
size-makeT x l r with leq (rank r) (rank l)
... | true  = refl
... | false = cong suc (+-comm (size r) (size l))

size-merge : ∀ h₁ h₂ → size (merge h₁ h₂) ≡ size h₁ + size h₂
size-merge leaf h₂ = refl
size-merge h₁@(node _ _ _ _) leaf = sym (+-zero (size h₁))
size-merge h₁@(node k x l₁ r₁) h₂@(node j y l₂ r₂) =
  if-elim (λ h → size h ≡ size h₁ + size h₂) (leq x y)
    (λ _ → trans (size-makeT x l₁ (merge r₁ h₂))
           (cong suc (trans (cong (size l₁ +_) (size-merge r₁ h₂))
                            (sym (+-assoc (size l₁) (size r₁) (size h₂))))))
    (λ _ → trans (size-makeT y l₂ (merge h₁ r₂))
           (trans (cong suc (trans (cong (size l₂ +_) (size-merge h₁ r₂))
                            (trans (sym (+-assoc (size l₂) (size h₁) (size r₂)))
                            (trans (cong (_+ size r₂) (+-comm (size l₂) (size h₁)))
                                   (+-assoc (size h₁) (size l₂) (size r₂))))))
                  (sym (+-suc (size h₁) (size l₂ + size r₂)))))

drain : Nat → Heap → List Nat
drain zero    h              = []
drain (suc n) leaf           = []
drain (suc n) (node _ x l r) = x ∷ drain n (merge l r)

fromList : List Nat → Heap
fromList []       = leaf
fromList (x ∷ xs) = insert x (fromList xs)

length : List Nat → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

heapsort : List Nat → List Nat
heapsort xs = drain (length xs) (fromList xs)

-- Sorted: every element is at most the next.
_≤ʰ_ : Nat → List Nat → Set
b ≤ʰ []      = ⊤
b ≤ʰ (y ∷ _) = b ≤ y

data Sorted : List Nat → Set where
  []  : Sorted []
  _∷_ : ∀ {x xs} → x ≤ʰ xs → Sorted xs → Sorted (x ∷ xs)

drain-bound : ∀ {b} n h → b ≤ᴴ h → b ≤ʰ drain n h
drain-bound zero    h              p = tt
drain-bound (suc n) leaf           p = tt
drain-bound (suc n) (node _ x l r) p = p

drain-sorted : ∀ n h → Ordered h → Sorted (drain n h)
drain-sorted zero    h              o = []
drain-sorted (suc n) leaf           o = []
drain-sorted (suc n) (node _ x l r) (node pl pr ol or) =
  drain-bound n (merge l r) (merge-bound l r pl pr) ∷
  drain-sorted n (merge l r) (merge-ordered l r ol or)

countL : Nat → List Nat → Nat
countL n []       = 0
countL n (x ∷ xs) = one n x + countL n xs

drain-count : ∀ k n h → size h ≡ n → countL k (drain n h) ≡ count k h
drain-count k zero    leaf           e = refl
drain-count k zero    (node _ _ _ _) ()
drain-count k (suc n) leaf           e = refl
drain-count k (suc n) (node _ x l r) e =
  cong (one k x +_)
       (trans (drain-count k n (merge l r) (trans (size-merge l r) (suc-inj e)))
              (merge-count k l r))
  where
  suc-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
  suc-inj refl = refl

fromList-ordered : ∀ xs → Ordered (fromList xs)
fromList-ordered []       = leaf
fromList-ordered (x ∷ xs) = insert-ordered x (fromList xs) (fromList-ordered xs)

fromList-size : ∀ xs → size (fromList xs) ≡ length xs
fromList-size []       = refl
fromList-size (x ∷ xs) =
  trans (size-merge (singleton x) (fromList xs)) (cong suc (fromList-size xs))

fromList-count : ∀ n xs → count n (fromList xs) ≡ countL n xs
fromList-count n []       = refl
fromList-count n (x ∷ xs) =
  trans (insert-count n x (fromList xs)) (cong (one n x +_) (fromList-count n xs))

heapsort-sorted : ∀ xs → Sorted (heapsort xs)
heapsort-sorted xs = drain-sorted (length xs) (fromList xs) (fromList-ordered xs)

-- Every value occurs as often in the output as in the input.
heapsort-permutes : ∀ n xs → countL n (heapsort xs) ≡ countL n xs
heapsort-permutes n xs =
  trans (drain-count n (length xs) (fromList xs) (fromList-size xs))
        (fromList-count n xs)

------------------------------------------------------------------------
-- Computed

queue : Heap
queue = insert 5 (insert 1 (insert 4 (insert 1 (insert 3 leaf))))

min-computed : findMin queue ≡ just 1
min-computed = refl

next-computed : findMin (deleteMin (deleteMin queue)) ≡ just 3
next-computed = refl

sort-computed : heapsort (3 ∷ 1 ∷ 4 ∷ 1 ∷ 5 ∷ 9 ∷ 2 ∷ 6 ∷ []) ≡
                1 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 9 ∷ []
sort-computed = refl
