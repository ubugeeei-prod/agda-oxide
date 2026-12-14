{-# OPTIONS --safe --without-K #-}

module tree where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A green node is a token that owns a non-empty run of source bytes, or an
-- inner node with any number of children. It stores its width but no
-- position. A red view adds the position: the offset of a child is the
-- offset of its parent plus the widths of the children before it.

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} →
  x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-assoc : ∀ {A : Set} (xs ys zs : List A) →
  (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (λ r → x ∷ r) (++-assoc xs ys zs)

++-identityʳ : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-identityʳ [] = refl
++-identityʳ (x ∷ xs) = cong (λ r → x ∷ r) (++-identityʳ xs)

length : ∀ {A : Set} → List A → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)

length-++ : ∀ {A : Set} (xs ys : List A) →
  length (xs ++ ys) ≡ length xs + length ys
length-++ [] ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

drop : ∀ {A : Set} → ℕ → List A → List A
drop zero xs = xs
drop (suc n) [] = []
drop (suc n) (x ∷ xs) = drop n xs

drop-length-++ : ∀ {A : Set} (xs ys : List A) →
  drop (length xs) (xs ++ ys) ≡ ys
drop-length-++ [] ys = refl
drop-length-++ (x ∷ xs) ys = drop-length-++ xs ys

concat : ∀ {A : Set} → List (List A) → List A
concat [] = []
concat (xs ∷ xss) = xs ++ concat xss

------------------------------------------------------------------------
-- Green nodes

data Green : Set where
  token : (b : ℕ) (bs : List ℕ) → Green
  node : List Green → Green

-- The source text a node stands for, and the width it caches.
mutual
  text : Green → List ℕ
  text (token b bs) = b ∷ bs
  text (node gs) = texts gs

  texts : List Green → List ℕ
  texts [] = []
  texts (g ∷ gs) = text g ++ texts gs

mutual
  width : Green → ℕ
  width (token b bs) = suc (length bs)
  width (node gs) = widths gs

  widths : List Green → ℕ
  widths [] = zero
  widths (g ∷ gs) = width g + widths gs

-- Widths add up: the cached width is the length of the text.
mutual
  length-text : ∀ g → length (text g) ≡ width g
  length-text (token b bs) = refl
  length-text (node gs) = length-texts gs

  length-texts : ∀ gs → length (texts gs) ≡ widths gs
  length-texts [] = refl
  length-texts (g ∷ gs) =
    trans (length-++ (text g) (texts gs))
      (cong₂ _+_ (length-text g) (length-texts gs))

------------------------------------------------------------------------
-- Reconstruction

-- Output visits the tokens in order with an explicit continuation instead
-- of concatenating at every node: leaves g k is the tokens of g before k.
mutual
  leaves : Green → List (List ℕ) → List (List ℕ)
  leaves (token b bs) k = (b ∷ bs) ∷ k
  leaves (node gs) k = leaves* gs k

  leaves* : List Green → List (List ℕ) → List (List ℕ)
  leaves* [] k = k
  leaves* (g ∷ gs) k = leaves g (leaves* gs k)

-- The tokens in order spell the text: nothing is lost between nodes.
mutual
  concat-leaves : ∀ g k → concat (leaves g k) ≡ text g ++ concat k
  concat-leaves (token b bs) k = refl
  concat-leaves (node gs) k = concat-leaves* gs k

  concat-leaves* : ∀ gs k → concat (leaves* gs k) ≡ texts gs ++ concat k
  concat-leaves* [] k = refl
  concat-leaves* (g ∷ gs) k =
    trans
      (trans (concat-leaves g (leaves* gs k))
        (cong (λ r → text g ++ r) (concat-leaves* gs k)))
      (sym (++-assoc (text g) (texts gs) (concat k)))

lossless : ∀ g → concat (leaves g []) ≡ text g
lossless g = trans (concat-leaves g []) (++-identityʳ (text g))

------------------------------------------------------------------------
-- Red offsets

texts-++ : ∀ gs hs → texts (gs ++ hs) ≡ texts gs ++ texts hs
texts-++ [] hs = refl
texts-++ (g ∷ gs) hs =
  trans (cong (λ r → text g ++ r) (texts-++ gs hs))
    (sym (++-assoc (text g) (texts gs) (texts hs)))

-- A child preceded by the siblings pre starts widths pre bytes into its
-- parent: dropping that many bytes of the parent's text leaves the child's
-- text followed by that of the later siblings. This is the offset a red
-- view adds, and the start the parent caches for byte lookup.
child-offset : ∀ pre g post →
  drop (widths pre) (texts (pre ++ g ∷ post)) ≡ text g ++ texts post
child-offset pre g post =
  trans (cong₂ drop (sym (length-texts pre)) (texts-++ pre (g ∷ post)))
    (drop-length-++ (texts pre) (text g ++ texts post))

-- An empty node, as error recovery inserts, is invisible in the text and
-- shifts no later sibling.
empty-node-text : ∀ pre post →
  texts (pre ++ node [] ∷ post) ≡ texts (pre ++ post)
empty-node-text pre post =
  trans (texts-++ pre (node [] ∷ post)) (sym (texts-++ pre post))

empty-node-width : ∀ pre post →
  widths (pre ++ node [] ∷ post) ≡ widths (pre ++ post)
empty-node-width [] post = refl
empty-node-width (g ∷ pre) post =
  cong (λ w → width g + w) (empty-node-width pre post)

------------------------------------------------------------------------
-- Queries

-- Every node, parents before children and siblings left to right.
mutual
  preorder : Green → List Green
  preorder (token b bs) = token b bs ∷ []
  preorder (node gs) = node gs ∷ preorders gs

  preorders : List Green → List Green
  preorders [] = []
  preorders (g ∷ gs) = preorder g ++ preorders gs

find : (Green → Bool) → List Green → Maybe Green
find p [] = nothing
find p (g ∷ gs) with p g
... | true = just g
... | false = find p gs

-- The first node in preorder that satisfies a predicate.
query : (Green → Bool) → Green → Maybe Green
query p g = find p (preorder g)

-- A search that succeeds returns a node the predicate holds for.
find-sound : ∀ p gs {g} → find p gs ≡ just g → p g ≡ true
find-sound p (h ∷ gs) q with p h in holds
find-sound p (h ∷ gs) refl | true = holds
find-sound p (h ∷ gs) q | false = find-sound p gs q

query-sound : ∀ p root {g} → query p root ≡ just g → p g ≡ true
query-sound p root = find-sound p (preorder root)

-- Children are a list here and an array with cached starts in the
-- implementation. Hash consing, node identity, the explicit traversal
-- stack, and the bound on interned nodes are not modelled. One step of the
-- binary search for a byte is modelled below. This is not a refinement
-- proof of the OxCaml code.

------------------------------------------------------------------------
-- Finding the child that holds a byte

-- `at_byte` descends from a node to the child whose bytes contain a
-- relative position. Each inner node caches `starts`, the prefix sums of
-- its children's widths, and an upper-bound binary search counts the
-- starts at or before the position; the child before that count holds it.
-- Zero-width recovery nodes share their start with the next child, and the
-- upper bound skips them. The model proves one descent step for any split
-- point between `low` and `high`, so the halving in the native code is one
-- instance; it does not model the arithmetic of the midpoint, the arrays,
-- or the outer loop over levels, which repeats the same step.

infix 4 _≤_ _<_
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

true≢false : true ≡ false → ⊥
true≢false ()

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n below = z≤n
≤-trans (s≤s below) (s≤s above) = s≤s (≤-trans below above)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s below) = s≤s (≤-step below)

≤-pred : ∀ {m n} → suc m ≤ suc n → m ≤ n
≤-pred (s≤s below) = below

≤-antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
≤-antisym z≤n z≤n = refl
≤-antisym (s≤s below) (s≤s above) = cong suc (≤-antisym below above)

≤-+ʳ : ∀ m n → m ≤ m + n
≤-+ʳ zero n = z≤n
≤-+ʳ (suc m) n = s≤s (≤-+ʳ m n)

+-zero : ∀ m → m + zero ≡ m
+-zero zero = refl
+-zero (suc m) = cong suc (+-zero m)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
≡-≤ {m} refl = ≤-refl m

+-monoˡ : ∀ {m n} k → m ≤ n → m + k ≤ n + k
+-monoˡ k z≤n = ≤-trans (≤-+ʳ k _) (≡-≤ (+-comm′ k _))
  where
  +-comm′ : ∀ a b → a + b ≡ b + a
  +-comm′ zero b = sym (+-zero b)
  +-comm′ (suc a) b = trans (cong suc (+-comm′ a b)) (sym (+-suc b a))
+-monoˡ k (s≤s below) = s≤s (+-monoˡ k below)

-- Boolean comparison as the native `<=`.
leq : ℕ → ℕ → Bool
leq zero n = true
leq (suc m) zero = false
leq (suc m) (suc n) = leq m n

leq-sound : ∀ m n → leq m n ≡ true → m ≤ n
leq-sound zero n holds = z≤n
leq-sound (suc m) (suc n) holds = s≤s (leq-sound m n holds)

leq-refuted : ∀ m n → leq m n ≡ false → n < m
leq-refuted (suc m) zero refuted = s≤s z≤n
leq-refuted (suc m) (suc n) refuted = s≤s (leq-refuted m n refuted)

leq-complete : ∀ {m n} → m ≤ n → leq m n ≡ true
leq-complete z≤n = refl
leq-complete (s≤s below) = leq-complete below

-- The upper-bound search over a predicate that holds on a prefix. `pick`
-- chooses the probe; the native code takes low + (high - low) / 2.
Prefix : (ℕ → Bool) → Set
Prefix holds = ∀ i j → i ≤ j → holds j ≡ true → holds i ≡ true

search : (ℕ → Bool) → (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
search holds pick zero low high = low
search holds pick (suc fuel) low high with leq high low
... | true = low
... | false with holds (pick low high)
...   | true = search holds pick fuel (suc (pick low high)) high
...   | false = search holds pick fuel low (pick low high)

Below : (ℕ → Bool) → ℕ → Set
Below holds low = ∀ i → i < low → holds i ≡ true

Above : (ℕ → Bool) → ℕ → ℕ → Set
Above holds high size = ∀ i → high ≤ i → i < size → holds i ≡ false

infixr 2 _×_
infixr 4 _,_
data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

-- A probe lies in the open search range.
Picks : (ℕ → ℕ → ℕ) → Set
Picks pick = ∀ low high → low < high →
  (low ≤ pick low high) × (pick low high < high)

<⇒≤ : ∀ {m n} → m < n → m ≤ n
<⇒≤ (s≤s below) = ≤-step below

-- A failed probe fails for every later index.
refuted : ∀ (holds : ℕ → Bool) (pick : ℕ → ℕ → ℕ) → Prefix holds →
  ∀ (low high : ℕ) →
  holds (pick low high) ≡ false → ∀ {size} → Above holds (pick low high) size
refuted holds pick prefix low high probe i from within with holds i in present
... | false = refl
... | true =
  ⊥-elim (true≢false (trans (sym (prefix (pick low high) i from present)) probe))

-- The result is the boundary of the prefix: the predicate holds before it
-- and fails from it to the end. Fuel `high - low` suffices, because every
-- probe narrows the range by at least one.
search-boundary : ∀ (holds : ℕ → Bool) (pick : ℕ → ℕ → ℕ) →
  Prefix holds → Picks pick → ∀ (size fuel low high : ℕ) → Below holds low → Above holds high size →
  low ≤ high → high ≤ size → high ≤ low + fuel →
  Below holds (search holds pick fuel low high) ×
  Above holds (search holds pick fuel low high) size ×
  (search holds pick fuel low high ≤ size)
search-boundary holds pick prefix picks size zero low high below above
  ordered inside enough =
  below ,
  (λ i from within → above i
    (≤-trans enough (≤-trans (≡-≤ (+-zero low)) from)) within) ,
  ≤-trans ordered inside
search-boundary holds pick prefix picks size (suc fuel) low high below above
  ordered inside enough with leq high low in stop
... | true =
  below ,
  (λ i from within → above i (≤-trans (leq-sound high low stop) from) within) ,
  ≤-trans ordered inside
... | false with picks low high (leq-refuted high low stop)
...   | after-low , before-high with holds (pick low high) in probe
...     | true =
  search-boundary holds pick prefix picks size fuel (suc (pick low high)) high
    (λ i earlier → prefix i (pick low high) (≤-pred earlier) probe)
    above before-high inside
    (≤-trans enough (≤-trans (≡-≤ (+-suc low fuel))
      (s≤s (+-monoˡ fuel after-low))))
...     | false =
  search-boundary holds pick prefix picks size fuel low (pick low high)
    below (refuted holds pick prefix low high probe) after-low
    (≤-trans (<⇒≤ before-high) inside)
    (≤-pred (≤-trans before-high (≤-trans enough (≡-≤ (+-suc low fuel)))))

-- Cached starts are prefix sums of the child widths.
start : List ℕ → ℕ → ℕ
start widths zero = zero
start [] (suc index) = zero
start (width ∷ widths) (suc index) = width + start widths index

width-at : List ℕ → ℕ → ℕ
width-at [] index = zero
width-at (width ∷ widths) zero = width
width-at (width ∷ widths) (suc index) = width-at widths index

+-assoc : ∀ l m n → (l + m) + n ≡ l + (m + n)
+-assoc zero m n = refl
+-assoc (suc l) m n = cong suc (+-assoc l m n)

+-monoʳ : ∀ k {m n} → m ≤ n → k + m ≤ k + n
+-monoʳ zero below = below
+-monoʳ (suc k) below = s≤s (+-monoʳ k below)

start-next : ∀ widths index → index < length widths →
  start widths (suc index) ≡ start widths index + width-at widths index
start-next (width ∷ widths) zero inside = +-zero width
start-next (width ∷ widths) (suc index) (s≤s inside) =
  trans (cong (width +_) (start-next widths index inside))
    (sym (+-assoc width (start widths index) (width-at widths index)))

start-mono : ∀ widths {i j} → i ≤ j → start widths i ≤ start widths j
start-mono widths z≤n = z≤n
start-mono [] (s≤s below) = z≤n
start-mono (width ∷ widths) (s≤s below) = +-monoʳ width (start-mono widths below)

-- The probe: does child `index` start at or before the position?
starts-before : List ℕ → ℕ → ℕ → Bool
starts-before widths relative index = leq (start widths index) relative

starts-prefix : ∀ widths relative → Prefix (starts-before widths relative)
starts-prefix widths relative i j below holds =
  leq-complete (≤-trans (start-mono widths below)
    (leq-sound (start widths j) relative holds))

data _⊎_ (A B : Set) : Set where
  left : A → A ⊎ B
  right : B → A ⊎ B

≤-cases : ∀ {m n} → m ≤ n → (m < n) ⊎ (m ≡ n)
≤-cases {zero} {zero} z≤n = right refl
≤-cases {zero} {suc n} z≤n = left (s≤s z≤n)
≤-cases (s≤s below) with ≤-cases below
... | left smaller = left (s≤s smaller)
... | right same = right (cong suc same)

-- The child before the boundary holds the position: it starts at or
-- before it and ends after it, so it has positive width.
Holds : List ℕ → ℕ → ℕ → Set
Holds widths relative index =
  index < length widths ×
  start widths index ≤ relative ×
  relative < start widths index + width-at widths index

data Child (widths : List ℕ) (relative result : ℕ) : Set where
  child : ∀ index → result ≡ suc index → Holds widths relative index →
    Child widths relative result

no-between : ∀ {m n} → m ≤ n → suc n ≤ m → ⊥
no-between z≤n ()
no-between (s≤s below) (s≤s above) = no-between below above

nonempty : ∀ widths relative → relative < start widths (length widths) →
  zero < length widths
nonempty (width ∷ widths) relative inside = s≤s z≤n

boundary-child : ∀ widths relative result → relative < start widths (length widths) →
  Below (starts-before widths relative) result →
  Above (starts-before widths relative) result (length widths) →
  result ≤ length widths → Child widths relative result
boundary-child widths relative zero inside below above bounded =
  ⊥-elim (true≢false (above zero z≤n (nonempty widths relative inside)))
boundary-child widths relative (suc index) inside below above bounded =
  child index refl
    (bounded ,
     leq-sound (start widths index) relative (below index (≤-refl (suc index))) ,
     ends (≤-cases bounded))
  where
  ends : (suc index < length widths) ⊎ (suc index ≡ length widths) →
    relative < start widths index + width-at widths index
  ends (left more) = ≤-trans
    (leq-refuted (start widths (suc index)) relative
      (above (suc index) (≤-refl (suc index)) more))
    (≡-≤ (start-next widths index bounded))
  ends (right last) = ≤-trans inside
    (≡-≤ (trans (cong (start widths) (sym last)) (start-next widths index bounded)))

nothing-below : ∀ {holds} → Below holds zero
nothing-below i ()

-- Searching all children of a node for a position inside it returns one
-- more than the index of the child that holds the position.
at-byte : ∀ widths relative (pick : ℕ → ℕ → ℕ) → Picks pick →
  relative < start widths (length widths) →
  Child widths relative
    (search (starts-before widths relative) pick (length widths) zero
      (length widths))
at-byte widths relative pick picks inside
  with search-boundary (starts-before widths relative) pick
         (starts-prefix widths relative) picks (length widths) (length widths)
         zero (length widths) nothing-below
         (λ i from within → ⊥-elim (no-between from within))
         z≤n (≤-refl (length widths)) (≤-refl (length widths))
... | below , above , bounded =
  boundary-child widths relative
    (search (starts-before widths relative) pick (length widths) zero
      (length widths))
    inside below above bounded

-- The native midpoint, low + (high - low) / 2, on a zero-width recovery
-- node between two tokens: position 2 is the first byte of the third child,
-- so the search returns 3 and the empty second child is skipped.
open import Agda.Builtin.Nat using (_-_; div-helper)

halve : ℕ → ℕ → ℕ
halve low high = low + div-helper 0 1 (high - low) 1

_ : search (starts-before (2 ∷ 0 ∷ 3 ∷ []) 2) halve 3 0 3 ≡ 3
_ = refl

------------------------------------------------------------------------
-- The native midpoint stays inside the range

-- `div-helper 0 1 n 1` is Agda's builtin for n / 2, which is OCaml's `/` on
-- the non-negative operands the search passes. OCaml computes `high - low`
-- without wrapping because 0 ≤ low < high ≤ max_int; that range argument,
-- not this model, covers machine integers.
div-bounded : ∀ k m n j → div-helper k m n j ≤ k + n
div-bounded k m zero j = ≡-≤ (sym (+-zero k))
div-bounded k m (suc n) zero =
  ≤-trans (div-bounded (suc k) m n m) (≡-≤ (sym (+-suc k n)))
div-bounded k m (suc n) (suc j) =
  ≤-trans (div-bounded k m n j) (≤-trans (≤-step (≤-refl (k + n)))
    (≡-≤ (sym (+-suc k n))))

half-below : ∀ n → div-helper 0 1 (suc n) 1 < suc n
half-below zero = s≤s z≤n
half-below (suc n) = s≤s (div-bounded 1 1 n 1)

halve-picks : Picks halve
halve-picks low zero ()
halve-picks zero (suc high) inside = z≤n , half-below high
halve-picks (suc low) (suc high) (s≤s inside)
  with halve-picks low high inside
... | from , below = s≤s from , s≤s below

-- So the search with the native midpoint finds the child holding every
-- position inside a node.
at-byte-native : ∀ widths relative →
  relative < start widths (length widths) →
  Child widths relative
    (search (starts-before widths relative) halve (length widths) zero
      (length widths))
at-byte-native widths relative = at-byte widths relative halve halve-picks

------------------------------------------------------------------------
-- The bounded interning cache

-- `intern` looks the candidate up by structural equality. A hit returns
-- the cached node. A miss adds the candidate while the cache holds fewer
-- than `capacity` nodes, and returns the candidate either way. The model
-- reads a node through its structural key, which stands for kind, width,
-- and spelling or children, and its identity, which stands for physical
-- identity. Hashing is abstracted: the lookup finds an equal key or none.
module Interning where

  open import Agda.Builtin.Nat using (_==_) renaming (_<_ to _<ᵇ_)

  record Entry : Set where
    constructor entry
    field
      key id : ℕ

  choose : Bool → ℕ → Maybe ℕ → Maybe ℕ
  choose true i rest = just i
  choose false i rest = rest

  lookup : ℕ → List Entry → Maybe ℕ
  lookup k [] = nothing
  lookup k (entry k′ i ∷ rest) = choose (k′ == k) i (lookup k rest)

  record Result : Set where
    constructor result
    field
      returned : ℕ
      cache : List Entry

  -- On a miss: add while there is room.
  on-miss : Bool → List Entry → ℕ → ℕ → Result
  on-miss true cache k i = result i (entry k i ∷ cache)
  on-miss false cache k i = result i cache

  on-lookup : ℕ → List Entry → ℕ → ℕ → Maybe ℕ → Result
  on-lookup capacity cache k i (just existing) = result existing cache
  on-lookup capacity cache k i nothing = on-miss (length cache <ᵇ capacity) cache k i

  intern : ℕ → List Entry → ℕ → ℕ → Result
  intern capacity cache k i = on-lookup capacity cache k i (lookup k cache)

  <ᵇ-suc : ∀ m n → (m <ᵇ n) ≡ true → suc m ≤ n
  <ᵇ-suc zero (suc n) p = s≤s z≤n
  <ᵇ-suc (suc m) (suc n) p = s≤s (<ᵇ-suc m n p)

  -- `cached_nodes` never exceeds the capacity.
  bounded : ∀ capacity cache k i → length cache ≤ capacity →
    length (Result.cache (intern capacity cache k i)) ≤ capacity
  bounded capacity cache k i le = on (lookup k cache)
    where
    miss : ∀ b → (length cache <ᵇ capacity) ≡ b →
      length (Result.cache (on-miss b cache k i)) ≤ capacity
    miss true room = <ᵇ-suc (length cache) capacity room
    miss false full = le
    on : ∀ m → length (Result.cache (on-lookup capacity cache k i m)) ≤ capacity
    on (just existing) = le
    on nothing = miss (length cache <ᵇ capacity) refl

  -- A hit returns the cached node and leaves the cache alone.
  hit : ∀ capacity cache k i existing → lookup k cache ≡ just existing →
    intern capacity cache k i ≡ result existing cache
  hit capacity cache k i existing found = cong (on-lookup capacity cache k i) found

  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero p = refl
  ==-sound (suc m) (suc n) p = cong suc (==-sound m n p)

  -- Interning never forgets: every key cached before is cached after with
  -- the same node.
  persist : ∀ capacity cache k i k′ i′ → lookup k′ cache ≡ just i′ →
    lookup k′ (Result.cache (intern capacity cache k i)) ≡ just i′
  persist capacity cache k i k′ i′ found = on (lookup k cache) refl
    where
    miss : ∀ b → lookup k cache ≡ nothing →
      lookup k′ (Result.cache (on-miss b cache k i)) ≡ just i′
    miss true absent = settle (k == k′) refl
      where
      settle : ∀ c → (k == k′) ≡ c →
        lookup k′ (entry k i ∷ cache) ≡ just i′
      settle true same = ⊥-elim (absurd (trans (sym absent)
        (trans (cong (λ x → lookup x cache) (==-sound k k′ same)) found)))
        where
        absurd : nothing ≡ just i′ → ⊥
        absurd ()
      settle false other = trans (cong (λ c → choose c i (lookup k′ cache)) other) found
    miss false absent = found
    on : ∀ m → lookup k cache ≡ m →
      lookup k′ (Result.cache (on-lookup capacity cache k i m)) ≡ just i′
    on (just existing) eq = found
    on nothing eq = miss (length cache <ᵇ capacity) eq

  -- A miss with room caches the candidate under its key.
  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  added : ∀ capacity cache k i → lookup k cache ≡ nothing →
    (length cache <ᵇ capacity) ≡ true →
    lookup k (Result.cache (intern capacity cache k i)) ≡ just i
  added capacity cache k i absent room =
    trans (cong (λ m → lookup k (Result.cache (on-lookup capacity cache k i m))) absent)
      (trans (cong (λ b → lookup k (Result.cache (on-miss b cache k i))) room)
        (cong (λ c → choose c i (lookup k cache)) (==-refl k)))

  -- So within the capacity a store shares: once a node is cached, every
  -- later structurally equal node, after any other interning, is it.
  run : ℕ → List Entry → List Entry → List Entry
  run capacity cache [] = cache
  run capacity cache (entry k i ∷ rest) =
    run capacity (Result.cache (intern capacity cache k i)) rest

  run-persist : ∀ capacity cache steps k i → lookup k cache ≡ just i →
    lookup k (run capacity cache steps) ≡ just i
  run-persist capacity cache [] k i found = found
  run-persist capacity cache (entry k′ i′ ∷ rest) k i found =
    run-persist capacity _ rest k i (persist capacity cache k′ i′ k i found)

  shared : ∀ capacity cache k i steps j → lookup k cache ≡ just i →
    Result.returned (intern capacity (run capacity cache steps) k j) ≡ i
  shared capacity cache k i steps j found =
    cong Result.returned (hit capacity (run capacity cache steps) k j i
      (run-persist capacity cache steps k i found))
