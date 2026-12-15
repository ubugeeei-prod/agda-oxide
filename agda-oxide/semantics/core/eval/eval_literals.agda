{-# OPTIONS --safe --without-K #-}

module eval_literals where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import eval_bounds using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-step; +-suc; +-zero; sym)

------------------------------------------------------------------------
-- Literal case lookup reads only inside the table

-- `literal_branch` searches the sorted literal cases of a case tree and
-- reads `cases` with `Iarray.unsafe_get` at `lower + (upper - lower) / 2`,
-- recursing on `[lower, middle)` or `[middle + 1, upper)`. The model takes
-- the comparison with each key as an input and proves that every index the
-- search reads lies in the range it started with, so a search over
-- `[0, length cases)` never reads outside the table. `/` is Agda's builtin
-- `div-helper`, equal to OCaml's `/` on these non-negative operands. Literal
-- comparison, the work charge, and the branch returned are not modelled;
-- this is not a refinement proof of eval.ml.

open import Agda.Builtin.Nat using (div-helper) renaming (_<_ to _<ᵇ_)
open import Agda.Builtin.Bool using (Bool; true; false)

div-bounded : ∀ k m n j → div-helper k m n j ≤ k + n
div-bounded k m zero j rewrite +-zero k = ≤-refl k
div-bounded k m (suc n) zero rewrite +-suc k n = div-bounded (suc k) m n m
div-bounded k m (suc n) (suc j) rewrite +-suc k n = ≤-step (div-bounded k m n j)

middle : ℕ → ℕ → ℕ
middle lower upper = lower + div-helper 0 1 (upper - lower) 1

-- The midpoint of a non-empty range lies inside it.
data Inside (lower upper index : ℕ) : Set where
  inside : lower ≤ index → suc index ≤ upper → Inside lower upper index

middle-inside : ∀ lower upper → suc lower ≤ upper →
  Inside lower upper (middle lower upper)
middle-inside zero (suc upper) nonempty = inside z≤n (half upper)
  where
  half : ∀ n → suc (div-helper 0 1 (suc n) 1) ≤ suc n
  half zero = s≤s z≤n
  half (suc n) = s≤s (div-bounded 1 1 n 1)
middle-inside (suc lower) (suc upper) (s≤s nonempty)
  with middle-inside lower upper nonempty
... | inside from below = inside (s≤s from) (s≤s below)

data Order : Set where
  less equal greater : Order

-- The indices `literal_branch` reads, given how the literal compares with
-- the key at each index.
probes : (ℕ → Order) → (fuel lower upper : ℕ) → List ℕ
probes order zero lower upper = []
probes order (suc fuel) lower upper with lower <ᵇ upper
... | false = []
... | true with order (middle lower upper)
...   | equal = middle lower upper ∷ []
...   | less = middle lower upper ∷ probes order fuel lower (middle lower upper)
...   | greater =
  middle lower upper ∷ probes order fuel (suc (middle lower upper)) upper

data All (P : ℕ → Set) : List ℕ → Set where
  [] : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

widen : ∀ {lower upper lower′ upper′ xs} → lower ≤ lower′ → upper′ ≤ upper →
  All (Inside lower′ upper′) xs → All (Inside lower upper) xs
widen from to [] = []
widen from to (inside low high ∷ rest) =
  inside (≤-trans from low) (≤-trans high to) ∷ widen from to rest

<ᵇ-true : ∀ m n → (m <ᵇ n) ≡ true → suc m ≤ n
<ᵇ-true zero (suc n) p = s≤s z≤n
<ᵇ-true (suc m) (suc n) p = s≤s (<ᵇ-true m n p)

-- Every read lies in the range the search started with.
probes-inside : ∀ order fuel lower upper →
  All (Inside lower upper) (probes order fuel lower upper)
probes-inside order zero lower upper = []
probes-inside order (suc fuel) lower upper with lower <ᵇ upper in nonempty
... | false = []
... | true with middle-inside lower upper (<ᵇ-true lower upper nonempty)
...   | inside from below with order (middle lower upper)
...     | equal = inside from below ∷ []
...     | less =
  inside from below ∷
    widen (≤-refl lower) (≤-trans (≤-step (≤-refl _)) below)
      (probes-inside order fuel lower (middle lower upper))
...     | greater =
  inside from below ∷
    widen (≤-step from) (≤-refl upper)
      (probes-inside order fuel (suc (middle lower upper)) upper)

------------------------------------------------------------------------
-- Literal case lookup finds every present literal

-- The bounds above do not say that the search succeeds. Here the keys of
-- `cases` are a function from index to ℕ that is monotone on the searched
-- range, and the order of the literal with each key is the order on ℕ. The
-- model proves that a search returns only an index whose key equals the
-- literal, and that when the literal is the key at some index of the range,
-- the search returns an index whose key equals it. The OCaml search has no
-- fuel; the model's fuel is any bound on the range length, so a search over
-- `[0, length cases)` with fuel `length cases` behaves like the native one.
-- The model assumes `compare_literals` is a total order with which `cases`
-- is sorted, and it represents literals by natural numbers; the sorting at
-- case-tree construction, text and mixed literals, and the work charge are
-- not modelled. This is not a refinement proof of eval.ml.

open import Agda.Builtin.Maybe using (Maybe; nothing; just)

data ⊥ : Set where

infix 4 _<_
_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

data Compare (x y : ℕ) : Set where
  less : x < y → Compare x y
  equal : x ≡ y → Compare x y
  greater : y < x → Compare x y

cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
cong-suc refl = refl

compare : ∀ x y → Compare x y
compare zero zero = equal refl
compare zero (suc y) = less (s≤s z≤n)
compare (suc x) zero = greater (s≤s z≤n)
compare (suc x) (suc y) with compare x y
... | less below = less (s≤s below)
... | equal same = equal (cong-suc same)
... | greater above = greater (s≤s above)

search : (ℕ → ℕ) → ℕ → (fuel lower upper : ℕ) → Maybe ℕ
search key x zero lower upper = nothing
search key x (suc fuel) lower upper with lower <ᵇ upper
... | false = nothing
... | true with compare x (key (middle lower upper))
...   | equal _ = just (middle lower upper)
...   | less _ = search key x fuel lower (middle lower upper)
...   | greater _ = search key x fuel (suc (middle lower upper)) upper

data Found (key : ℕ → ℕ) (x : ℕ) : Maybe ℕ → Set where
  found : ∀ index → key index ≡ x → Found key x (just index)

-- A returned index holds the literal.
search-sound : ∀ key x fuel lower upper index →
  search key x fuel lower upper ≡ just index → Found key x (just index)
search-sound key x zero lower upper index ()
search-sound key x (suc fuel) lower upper index with lower <ᵇ upper
... | false = λ ()
... | true with compare x (key (middle lower upper))
...   | equal same = λ where refl → found _ (sym same)
...   | less _ = search-sound key x fuel lower (middle lower upper) index
...   | greater _ = search-sound key x fuel (suc (middle lower upper)) upper index

Sorted : (ℕ → ℕ) → ℕ → ℕ → Set
Sorted key lower upper =
  ∀ i j → lower ≤ i → i ≤ j → j < upper → key i ≤ key j

narrow : ∀ {key lower upper lower′ upper′} → lower ≤ lower′ → upper′ ≤ upper →
  Sorted key lower upper → Sorted key lower′ upper′
narrow from to sorted i j low ordered high =
  sorted i j (≤-trans from low) ordered (≤-trans high to)

<-irrefl : ∀ {n} → n < n → ⊥
<-irrefl (s≤s below) = <-irrefl below

≤-<-trans : ∀ {l m n} → l ≤ m → m < n → l < n
≤-<-trans low high = ≤-trans (s≤s low) high

<-≤-trans : ∀ {l m n} → l < m → m ≤ n → l < n
<-≤-trans low high = ≤-trans low high

-- Either m ≤ n or n < m.
data Split (m n : ℕ) : Set where
  at-most : m ≤ n → Split m n
  above : n < m → Split m n

split : ∀ m n → Split m n
split zero n = at-most z≤n
split (suc m) zero = above (s≤s z≤n)
split (suc m) (suc n) with split m n
... | at-most below = at-most (s≤s below)
... | above over = above (s≤s over)

<ᵇ-false : ∀ m n → (m <ᵇ n) ≡ false → m < n → ⊥
<ᵇ-false zero (suc n) () below
<ᵇ-false (suc m) (suc n) result (s≤s below) = <ᵇ-false m n result below

≡-≤ : ∀ {l m n} → l ≡ m → m ≤ n → l ≤ n
≡-≤ refl below = below

≤-≡ : ∀ {l m n} → l ≤ m → m ≡ n → l ≤ n
≤-≡ below refl = below

-- A present literal is found when the fuel covers the range.
search-complete : ∀ key x fuel lower upper index →
  Sorted key lower upper → lower ≤ index → index < upper → key index ≡ x →
  upper ≤ lower + fuel → Found key x (search key x fuel lower upper)
search-complete key x zero lower upper index sorted low high present covered
  with <-irrefl (≤-trans (≤-<-trans low high) (≤-≡ covered (+-zero lower)))
... | ()
search-complete key x (suc fuel) lower upper index sorted low high present covered
  with lower <ᵇ upper in nonempty
... | false with <ᵇ-false lower upper nonempty (≤-<-trans low high)
...   | ()
search-complete key x (suc fuel) lower upper index sorted low high present covered
    | true with middle-inside lower upper (<ᵇ-true lower upper nonempty)
...   | inside from below with compare x (key (middle lower upper))
...     | equal same = found _ (sym same)
...     | less smaller with split (middle lower upper) index
...       | at-most later with <-irrefl (≤-trans (≡-≤ (cong-suc present) smaller)
                (sorted (middle lower upper) index from later high))
...         | ()
search-complete key x (suc fuel) lower upper index sorted low high present covered
    | true | inside from below | less smaller | above earlier =
  search-complete key x fuel lower (middle lower upper) index
    (narrow (≤-refl lower) (≤-trans (≤-step (≤-refl _)) below) sorted)
    low earlier present (shrink below covered)
  where
  shrink : ∀ {m u l f} → suc m ≤ u → u ≤ l + suc f → m ≤ l + f
  shrink {l = l} {f} (s≤s m≤) u≤ = unsuc (≤-trans (s≤s m≤) (≤-≡ u≤ (+-suc l f)))
    where
    unsuc : ∀ {a b} → suc a ≤ suc b → a ≤ b
    unsuc (s≤s below) = below
search-complete key x (suc fuel) lower upper index sorted low high present covered
    | true | inside from below | greater larger with split index (middle lower upper)
...       | at-most earlier with <-irrefl (≤-trans larger
                (≡-≤ (sym present) (sorted index (middle lower upper) low earlier below)))
...         | ()
search-complete key x (suc fuel) lower upper index sorted low high present covered
    | true | inside from below | greater larger | above later =
  search-complete key x fuel (suc (middle lower upper)) upper index
    (narrow (≤-step from) (≤-refl upper) sorted)
    later high present (grow from covered)
  where
  grow : ∀ {l m u f} → l ≤ m → u ≤ l + suc f → u ≤ suc m + f
  grow {l} {m} {u} {f} l≤m u≤ =
    ≤-trans u≤ (≡-≤ (+-suc l f) (s≤s (plus-mono l≤m)))
    where
    plus-mono : ∀ {a b} → a ≤ b → a + f ≤ b + f
    plus-mono z≤n = ≤-plus _
      where
      ≤-plus : ∀ b → f ≤ b + f
      ≤-plus zero = ≤-refl f
      ≤-plus (suc b) = ≤-step (≤-plus b)
    plus-mono (s≤s below) = s≤s (plus-mono below)

-- The native search over the whole table finds every present literal.
table-complete : ∀ key x length index → Sorted key 0 length →
  index < length → key index ≡ x → Found key x (search key x length 0 length)
table-complete key x length index sorted high present =
  search-complete key x length 0 length index sorted z≤n high present (≤-refl length)
