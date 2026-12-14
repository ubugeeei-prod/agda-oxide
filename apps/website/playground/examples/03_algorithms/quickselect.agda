module quickselect where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Quickselect: find the element of rank k, the k-th smallest counting
-- from zero, by partitioning around a pivot and searching one side.
--
-- Proved: for every list and every k below its length, quickselect
-- returns an element r of the list with exactly the rank k, stated with
-- duplicates in mind: at most k elements are below r, and more than k
-- elements are at most r. Partition is proved to split every
-- count. The recursion is bounded by fuel equal to the length, and the
-- proof shows that this fuel suffices. Computed: medians and order
-- statistics of sample lists.

infixr 2 _×_
infix  4 _≤_ _<_ _∈_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

not : Bool → Bool
not true  = false
not false = true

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

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

lower : ∀ {m n} → suc m ≤ n → m ≤ n
lower (s≤s p) = ≤-step p

m≤m+n : ∀ m n → m ≤ m + n
m≤m+n zero    n = z≤n
m≤m+n (suc m) n = s≤s (m≤m+n m n)

<-≤-trans : ∀ {a b c} → a < b → b ≤ c → a < c
<-≤-trans = ≤-trans

≤-<-trans : ∀ {a b c} → a ≤ b → b < c → a < c
≤-<-trans p q = ≤-trans (s≤s p) q

+-mono : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono {b = b} z≤n     q = ≤-trans q (plus-left b)
  where
  plus-left : ∀ b {d} → d ≤ b + d
  plus-left zero    = ≤-refl
  plus-left (suc b) = ≤-step (plus-left b)
+-mono (s≤s p) q = s≤s (+-mono p q)

+-zero : ∀ n → n + 0 ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

ltb : Nat → Nat → Bool
ltb m       zero    = false
ltb zero    (suc n) = true
ltb (suc m) (suc n) = ltb m n

ltb-true : ∀ m n → ltb m n ≡ true → m < n
ltb-true m       zero    ()
ltb-true zero    (suc n) e = s≤s z≤n
ltb-true (suc m) (suc n) e = s≤s (ltb-true m n e)

ltb-false : ∀ m n → ltb m n ≡ false → n ≤ m
ltb-false m       zero    e = z≤n
ltb-false zero    (suc n) ()
ltb-false (suc m) (suc n) e = s≤s (ltb-false m n e)

ltb-complete : ∀ {m n} → m < n → ltb m n ≡ true
ltb-complete {zero}  (s≤s p) = refl
ltb-complete {suc m} (s≤s p) = ltb-complete p

ltb-refute : ∀ {m n} → n ≤ m → ltb m n ≡ false
ltb-refute {m}     z≤n     = refl
ltb-refute {suc m} (s≤s p) = ltb-refute p

------------------------------------------------------------------------
-- Lists, filters and counts

data _∈_ (x : Nat) : List Nat → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

length : List Nat → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

-- The recursive result is passed once, so it is computed once.
keepIf : Bool → Nat → List Nat → List Nat
keepIf true  x xs = x ∷ xs
keepIf false x xs = xs

bump : Bool → Nat → Nat
bump true  n = suc n
bump false n = n

filter : (Nat → Bool) → List Nat → List Nat
filter P []       = []
filter P (x ∷ xs) = keepIf (P x) x (filter P xs)

count : (Nat → Bool) → List Nat → Nat
count P []       = 0
count P (x ∷ xs) = bump (P x) (count P xs)

filter-length : ∀ P xs → length (filter P xs) ≤ length xs
filter-length P []       = z≤n
filter-length P (x ∷ xs) with P x
... | true  = s≤s (filter-length P xs)
... | false = ≤-step (filter-length P xs)

∈-filter : ∀ {P r} xs → r ∈ filter P xs → (r ∈ xs) × (P r ≡ true)
∈-filter {P} (x ∷ xs) m with P x in e
∈-filter {P} (x ∷ xs) here      | true = here , e
∈-filter {P} (x ∷ xs) (there m) | true with ∈-filter xs m
... | i , p = there i , p
∈-filter {P} (x ∷ xs) m | false with ∈-filter xs m
... | i , p = there i , p

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

-- Splitting a list by Q splits the count of any P.
count-split : ∀ P Q xs →
  count P xs ≡ count P (filter Q xs) + count P (filter (λ x → not (Q x)) xs)
count-split P Q []       = refl
count-split P Q (x ∷ xs) with Q x
... | true with P x
...   | true  = cong suc (count-split P Q xs)
...   | false = count-split P Q xs
count-split P Q (x ∷ xs) | false with P x
...   | true  =
  trans (cong suc (count-split P Q xs))
        (sym (+-suc (count P (filter Q xs)) _))
...   | false = count-split P Q xs

count-all : ∀ P xs → (∀ {x} → x ∈ xs → P x ≡ true) → count P xs ≡ length xs
count-all P []       h = refl
count-all P (x ∷ xs) h rewrite h here = cong suc (count-all P xs (λ m → h (there m)))

count-none : ∀ P xs → (∀ {x} → x ∈ xs → P x ≡ false) → count P xs ≡ 0
count-none P []       h = refl
count-none P (x ∷ xs) h rewrite h here = count-none P xs (λ m → h (there m))

------------------------------------------------------------------------
-- Quickselect

lows highs : Nat → List Nat → List Nat
lows  p xs = filter (λ x → ltb x p) xs
highs p xs = filter (λ x → not (ltb x p)) xs

data Cmp (m n : Nat) : Set where
  less    : m < n → Cmp m n
  equal   : m ≡ n → Cmp m n
  greater : ∀ d → m ≡ suc (n + d) → Cmp m n

cmp : ∀ m n → Cmp m n
cmp zero    zero    = equal refl
cmp zero    (suc n) = less (s≤s z≤n)
cmp (suc m) zero    = greater m refl
cmp (suc m) (suc n) with cmp m n
... | less p      = less (s≤s p)
... | equal p     = equal (cong suc p)
... | greater d p = greater d (cong suc p)

-- The fuel bounds the recursion depth; the length always suffices.
select : Nat → Nat → List Nat → Maybe Nat
select zero    k xs       = nothing
select (suc f) k []       = nothing
select (suc f) k (p ∷ xs) with cmp k (length (lows p xs))
... | less _      = select f k (lows p xs)
... | equal _     = just p
... | greater d _ = select f d (highs p xs)

quickselect : Nat → List Nat → Maybe Nat
quickselect k xs = select (length xs) k xs

------------------------------------------------------------------------
-- The rank specification

below atMost : Nat → List Nat → Nat
below  r xs = count (λ x → ltb x r) xs
atMost r xs = count (λ x → ltb x (suc r)) xs

-- r has rank k in xs.
Rank : Nat → Nat → List Nat → Set
Rank r k xs = (below r xs ≤ k) × (k < atMost r xs)

Selected : Nat → List Nat → Nat → Set
Selected k xs r = (r ∈ xs) × Rank r k xs

-- Facts about the two sides of a partition around p.
low-lt : ∀ p {x} xs → x ∈ lows p xs → x < p
low-lt p {x} xs m with ∈-filter xs m
... | _ , e = ltb-true x p e

high-ge : ∀ p {x} xs → x ∈ highs p xs → p ≤ x
high-ge p {x} xs m with ∈-filter {λ y → not (ltb y p)} xs m
... | _ , e = ltb-false x p (not-true e)
  where
  not-true : ∀ {b} → not b ≡ true → b ≡ false
  not-true {false} refl = refl

low-in : ∀ p {x} xs → x ∈ lows p xs → x ∈ xs
low-in p xs m with ∈-filter xs m
... | i , _ = i

high-in : ∀ p {x} xs → x ∈ highs p xs → x ∈ xs
high-in p xs m with ∈-filter {λ y → not (ltb y p)} xs m
... | i , _ = i

split : ∀ P p xs → count P xs ≡ count P (lows p xs) + count P (highs p xs)
split P p xs = count-split P (λ x → ltb x p) xs

count-true : ∀ P x xs → P x ≡ true → count P (x ∷ xs) ≡ suc (count P xs)
count-true P x xs e = cong (λ b → bump b (count P xs)) e

count-false : ∀ P x xs → P x ≡ false → count P (x ∷ xs) ≡ count P xs
count-false P x xs e = cong (λ b → bump b (count P xs)) e

≤-by : ∀ {a b c} → a ≡ b → b ≤ c → a ≤ c
≤-by refl p = p

<-by : ∀ {a b c} → c ≡ b → a < b → a < c
<-by refl p = p

data Bool-cases (b : Bool) : Set where
  is-true  : b ≡ true → Bool-cases b
  is-false : b ≡ false → Bool-cases b

bool-cases : ∀ b → Bool-cases b
bool-cases true  = is-true refl
bool-cases false = is-false refl

-- Every element below the pivot is counted by a test that accepts them.
all-low : ∀ p xs q → (∀ {x} → x < p → ltb x q ≡ true) →
          count (λ x → ltb x q) (lows p xs) ≡ length (lows p xs)
all-low p xs q h = count-all _ (lows p xs) (λ i → h (low-lt p xs i))

-- The three cases of quickselect, each from the result on one side.

case-low : ∀ p xs k r → r ∈ lows p xs → Rank r k (lows p xs) → Rank r k (p ∷ xs)
case-low p xs k r m (b , a) = ≤-by lo-eq b , <-by hi-eq a
  where
  r<p = low-lt p xs m
  none : ∀ q → (∀ {x} → r < x → ltb x q ≡ false) →
         count (λ x → ltb x q) (highs p xs) ≡ 0
  none q h = count-none _ (highs p xs) (λ i → h (<-≤-trans r<p (high-ge p xs i)))
  lo-eq : below r (p ∷ xs) ≡ below r (lows p xs)
  lo-eq = trans (count-false _ p xs (ltb-refute (lower r<p)))
          (trans (split (λ x → ltb x r) p xs)
          (trans (cong (below r (lows p xs) +_) (none r (λ r<x → ltb-refute (lower r<x))))
                 (+-zero _)))
  hi-eq : atMost r (p ∷ xs) ≡ atMost r (lows p xs)
  hi-eq = trans (count-false _ p xs (ltb-refute r<p))
          (trans (split (λ x → ltb x (suc r)) p xs)
          (trans (cong (atMost r (lows p xs) +_) (none (suc r) (λ r<x → ltb-refute r<x)))
                 (+-zero _)))

case-pivot : ∀ p xs k → k ≡ length (lows p xs) → Rank p k (p ∷ xs)
case-pivot p xs k e = ≤-by (trans lo-eq (sym e)) ≤-refl , <-by hi-eq hi
  where
  lo-eq : below p (p ∷ xs) ≡ length (lows p xs)
  lo-eq = trans (count-false _ p xs (ltb-refute (≤-refl {p})))
          (trans (split (λ x → ltb x p) p xs)
          (trans (cong (below p (lows p xs) +_)
                       (count-none _ (highs p xs) (λ i → ltb-refute (high-ge p xs i))))
          (trans (+-zero _) (all-low p xs p ltb-complete))))
  hi-eq : atMost p (p ∷ xs) ≡ suc (length (lows p xs) + atMost p (highs p xs))
  hi-eq = trans (count-true _ p xs (ltb-complete (≤-refl {suc p})))
          (cong suc (trans (split (λ x → ltb x (suc p)) p xs)
                    (cong (_+ atMost p (highs p xs))
                          (all-low p xs (suc p) (λ x<p → ltb-complete (≤-step x<p))))))
  hi : k < suc (length (lows p xs) + atMost p (highs p xs))
  hi = subst (λ z → z < suc (length (lows p xs) + atMost p (highs p xs))) (sym e)
             (s≤s (m≤m+n (length (lows p xs)) _))

case-high : ∀ p xs k d r → k ≡ suc (length (lows p xs) + d) → r ∈ highs p xs →
            Rank r d (highs p xs) → Rank r k (p ∷ xs)
case-high p xs k d r e m (b , a) = lo (bool-cases (ltb p r)) , <-by hi-eq hi
  where
  p≤r = high-ge p xs m
  len = length (lows p xs)
  low-eq : below r xs ≡ len + below r (highs p xs)
  low-eq = trans (split (λ x → ltb x r) p xs)
                 (cong (_+ below r (highs p xs))
                       (all-low p xs r (λ x<p → ltb-complete (<-≤-trans x<p p≤r))))
  lo : Bool-cases (ltb p r) → below r (p ∷ xs) ≤ k
  lo (is-true t) =
    ≤-by (trans (count-true _ p xs t) (cong suc low-eq))
         (subst (λ z → suc (len + below r (highs p xs)) ≤ z) (sym e)
                (s≤s (+-mono (≤-refl {len}) b)))
  lo (is-false f) =
    ≤-by (trans (count-false _ p xs f) low-eq)
         (subst (λ z → len + below r (highs p xs) ≤ z) (sym e)
                (≤-step (+-mono (≤-refl {len}) b)))
  hi-eq : atMost r (p ∷ xs) ≡ suc (len + atMost r (highs p xs))
  hi-eq = trans (count-true _ p xs (ltb-complete (s≤s p≤r)))
          (cong suc (trans (split (λ x → ltb x (suc r)) p xs)
                    (cong (_+ atMost r (highs p xs))
                          (all-low p xs (suc r)
                             (λ x<p → ltb-complete (≤-step (<-≤-trans x<p p≤r)))))))
  hi : k < suc (len + atMost r (highs p xs))
  hi = subst (λ z → z < suc (len + atMost r (highs p xs))) (sym e)
             (s≤s (subst (λ z → z ≤ len + atMost r (highs p xs)) (+-suc len d)
                         (+-mono (≤-refl {len}) a)))

partition-length : ∀ p xs → length xs ≡ length (lows p xs) + length (highs p xs)
partition-length p xs =
  trans (sym (count-all (λ _ → true) xs (λ _ → refl)))
  (trans (split (λ _ → true) p xs)
         (cong₂ (count-all (λ _ → true) (lows p xs) (λ _ → refl))
                (count-all (λ _ → true) (highs p xs) (λ _ → refl))))
  where
  cong₂ : ∀ {a b c d} → a ≡ b → c ≡ d → a + c ≡ b + d
  cong₂ refl refl = refl

-- k < 1 + |lows| + |highs| and k = 1 + |lows| + d give d < |highs|.
fits : ∀ p xs k d → k ≡ suc (length (lows p xs) + d) → k < suc (length xs) →
       d < length (highs p xs)
fits p xs k d e k< rewrite e = cancel (length (lows p xs))
  (subst (λ n → length (lows p xs) + d < n) (partition-length p xs) (pred k<))
  where
  pred : ∀ {m n} → suc m < suc n → m < n
  pred (s≤s q) = q
  cancel : ∀ a {b c} → a + b < a + c → b < c
  cancel zero    q       = q
  cancel (suc a) (s≤s q) = cancel a q

-- Quickselect returns an element of rank k, given enough fuel.
select-correct : ∀ f k xs → length xs ≤ f → k < length xs →
                 Σ Nat (λ r → (select f k xs ≡ just r) × Selected k xs r)
select-correct zero    k []       _ ()
select-correct (suc f) k []       _ ()
select-correct zero    k (p ∷ xs) () _
select-correct (suc f) k (p ∷ xs) (s≤s len) k< with cmp k (length (lows p xs))
... | less k<l with select-correct f k (lows p xs)
                      (≤-trans (filter-length _ xs) len) k<l
...   | r , e , m , rank = r , e , there (low-in p xs m) , case-low p xs k r m rank
select-correct (suc f) k (p ∷ xs) (s≤s len) k< | equal e =
  p , refl , here , case-pivot p xs k e
select-correct (suc f) k (p ∷ xs) (s≤s len) k< | greater d e
  with select-correct f d (highs p xs) (≤-trans (filter-length _ xs) len) (fits p xs k d e k<)
...   | r , s , m , rank = r , s , there (high-in p xs m) , case-high p xs k d r e m rank

quickselect-correct : ∀ k xs → k < length xs →
                      Σ Nat (λ r → (quickselect k xs ≡ just r) × Selected k xs r)
quickselect-correct k xs = select-correct (length xs) k xs ≤-refl

------------------------------------------------------------------------
-- Computed

sample : List Nat
sample = 7 ∷ 2 ∷ 9 ∷ 4 ∷ 4 ∷ 1 ∷ 8 ∷ 3 ∷ 6 ∷ []

median : quickselect 4 sample ≡ just 4
median = refl

smallest : quickselect 0 sample ≡ just 1
smallest = refl

largest : quickselect 8 sample ≡ just 9
largest = refl

-- Duplicates share a rank range: ranks 3 and 4 are both 4.
duplicate : quickselect 3 sample ≡ just 4
duplicate = refl

out-of-range : quickselect 9 sample ≡ nothing
out-of-range = refl
