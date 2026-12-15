{-# OPTIONS --safe --without-K #-}

module index where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- One line of source is a sequence of decoded items. The index converts
-- between a byte offset in the line and a count of UTF-16 code units, and
-- shortens both walks with checkpoints.

data Item : Set where
  basic : (extra : ℕ) → Item -- U+0000–U+FFFF in suc extra bytes: one unit
  supplementary : Item -- above U+FFFF in four bytes: a surrogate pair
  malformed : Item -- a byte that is not UTF-8: one recovery unit

bytes : Item → ℕ
bytes (basic extra) = suc extra
bytes supplementary = 4
bytes malformed = 1

units : Item → ℕ
units (basic _) = 1
units supplementary = 2
units malformed = 1

infixr 5 _++_

_++_ : List Item → List Item → List Item
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

sum : (Item → ℕ) → List Item → ℕ
sum f [] = 0
sum f (x ∷ xs) = f x + sum f xs

-- The byte offset and the UTF-16 column reached after a run of items.
offset column : List Item → ℕ
offset = sum bytes
column = sum units

+-assoc : ∀ l m n → (l + m) + n ≡ l + (m + n)
+-assoc zero m n = refl
+-assoc (suc l) m n rewrite +-assoc l m n = refl

+-identityʳ : ∀ n → n + 0 ≡ n
+-identityʳ zero = refl
+-identityʳ (suc n) rewrite +-identityʳ n = refl

-- Offsets and columns are prefix sums, so a checkpoint may store both for a
-- prefix and a query may add what it decodes after the checkpoint.
sum-++ : ∀ f xs ys → sum f (xs ++ ys) ≡ sum f xs + sum f ys
sum-++ f [] ys = refl
sum-++ f (x ∷ xs) ys
  rewrite sum-++ f xs ys | +-assoc (f x) (sum f xs) (sum f ys) = refl

------------------------------------------------------------------------
-- From a byte offset to a column

infix 6 _∸?_

-- Subtraction that refuses to go below zero.
_∸?_ : ℕ → ℕ → Maybe ℕ
m ∸? zero = just m
zero ∸? suc n = nothing
suc m ∸? suc n = m ∸? n

m+n∸?m : ∀ m n → (m + n) ∸? m ≡ just n
m+n∸?m zero n = refl
m+n∸?m (suc m) n = m+n∸?m m n

-- `position` counts the units of the items that end at or before the target
-- byte. An item that does not fit before the target stops the walk.
locate : ℕ → List Item → ℕ
locate target [] = 0
locate target (s ∷ ss) with target ∸? bytes s
... | nothing = 0
... | just rest = units s + locate rest ss

-- Starting at a checkpoint (the offset and column of a prefix) gives the same
-- column as walking the whole line.
locate-resume : ∀ xs k ys →
  locate (offset xs + k) (xs ++ ys) ≡ column xs + locate k ys
locate-resume [] k ys = refl
locate-resume (x ∷ xs) k ys
  rewrite +-assoc (bytes x) (offset xs) k
        | m+n∸?m (bytes x) (offset xs + k)
        | locate-resume xs k ys
        | +-assoc (units x) (column xs) (locate k ys) = refl

locate-zero : ∀ ys → locate 0 ys ≡ 0
locate-zero [] = refl
locate-zero (basic _ ∷ ys) = refl
locate-zero (supplementary ∷ ys) = refl
locate-zero (malformed ∷ ys) = refl

-- An offset on an item boundary maps to the column of the items before it.
locate-offset : ∀ xs ys → locate (offset xs) (xs ++ ys) ≡ column xs
locate-offset [] ys = locate-zero ys
locate-offset (x ∷ xs) ys
  rewrite m+n∸?m (bytes x) (offset xs) | locate-offset xs ys = refl

-- An offset inside an item (k < bytes s) clamps backward to the item's start.
locate-clamp : ∀ xs s ys k → k ∸? bytes s ≡ nothing →
  locate (offset xs + k) (xs ++ s ∷ ys) ≡ column xs
locate-clamp xs s ys k inside
  rewrite locate-resume xs k (s ∷ ys) | inside = +-identityʳ (column xs)

------------------------------------------------------------------------
-- From a column to a byte offset

shift : ℕ → Maybe ℕ → Maybe ℕ
shift n nothing = nothing
shift n (just m) = just (n + m)

shift-zero : ∀ m → shift 0 m ≡ m
shift-zero nothing = refl
shift-zero (just m) = refl

shift-shift : ∀ a b m → shift a (shift b m) ≡ shift (a + b) m
shift-shift a b nothing = refl
shift-shift a b (just m) rewrite +-assoc a b m = refl

-- `byte_offset` consumes items until the requested units are used up. It
-- rejects a column past the end of the line and one that would fall between
-- the two units of a surrogate pair.
seek : ℕ → List Item → Maybe ℕ
seek zero ss = just 0
seek (suc c) [] = nothing
seek (suc c) (basic extra ∷ ss) = shift (suc extra) (seek c ss)
seek (suc c) (malformed ∷ ss) = shift 1 (seek c ss)
seek (suc zero) (supplementary ∷ ss) = nothing
seek (suc (suc c)) (supplementary ∷ ss) = shift 4 (seek c ss)

-- Starting at a checkpoint gives the same answer as walking the whole line.
seek-resume : ∀ xs c ys →
  seek (column xs + c) (xs ++ ys) ≡ shift (offset xs) (seek c ys)
seek-resume [] c ys rewrite shift-zero (seek c ys) = refl
seek-resume (basic extra ∷ xs) c ys
  rewrite seek-resume xs c ys | shift-shift (suc extra) (offset xs) (seek c ys) = refl
seek-resume (supplementary ∷ xs) c ys
  rewrite seek-resume xs c ys | shift-shift 4 (offset xs) (seek c ys) = refl
seek-resume (malformed ∷ xs) c ys
  rewrite seek-resume xs c ys | shift-shift 1 (offset xs) (seek c ys) = refl

-- The column after a run of items maps back to the byte offset after it.
seek-column : ∀ xs ys → seek (column xs) (xs ++ ys) ≡ just (offset xs)
seek-column [] ys = refl
seek-column (basic extra ∷ xs) ys rewrite seek-column xs ys = refl
seek-column (supplementary ∷ xs) ys rewrite seek-column xs ys = refl
seek-column (malformed ∷ xs) ys rewrite seek-column xs ys = refl

-- A column between the two units of a surrogate pair is rejected.
seek-split : ∀ xs ys → seek (column xs + 1) (xs ++ supplementary ∷ ys) ≡ nothing
seek-split xs ys = seek-resume xs 1 (supplementary ∷ ys)

-- A column past the end of the line is rejected.
seek-outside : ∀ xs n → seek (column xs + suc n) xs ≡ nothing
seek-outside [] n = refl
seek-outside (basic extra ∷ xs) n rewrite seek-outside xs n = refl
seek-outside (supplementary ∷ xs) n rewrite seek-outside xs n = refl
seek-outside (malformed ∷ xs) n rewrite seek-outside xs n = refl

------------------------------------------------------------------------
-- Round trip

-- Converting an item boundary to a position and back returns the same byte.
round-trip : ∀ xs ys →
  seek (locate (offset xs) (xs ++ ys)) (xs ++ ys) ≡ just (offset xs)
round-trip xs ys rewrite locate-offset xs ys = seek-column xs ys

-- Printable ASCII contributes one byte and one UTF-16 unit per item.
printable-run : ℕ → List Item
printable-run zero = []
printable-run (suc n) = basic 0 ∷ printable-run n

printable-run-offset : ∀ n → offset (printable-run n) ≡ n
printable-run-offset zero = refl
printable-run-offset (suc n) rewrite printable-run-offset n = refl

printable-run-column : ∀ n → column (printable-run n) ≡ n
printable-run-column zero = refl
printable-run-column (suc n) rewrite printable-run-column n = refl

-- A checkpoint at the end of the run advances both coordinates by its length.
locate-after-printable-run : ∀ n k ys →
  locate (n + k) (printable-run n ++ ys) ≡ n + locate k ys
locate-after-printable-run n k ys
  with locate-resume (printable-run n) k ys
... | equality rewrite printable-run-offset n | printable-run-column n = equality

seek-after-printable-run : ∀ n c ys →
  seek (n + c) (printable-run n ++ ys) ≡ shift n (seek c ys)
seek-after-printable-run n c ys
  with seek-resume (printable-run n) c ys
... | equality rewrite printable-run-column n | printable-run-offset n = equality

-- A malformed byte counts as one unit and one byte; the column inside the
-- surrogate pair that follows it is rejected, the column after it is byte 5.
_ : seek 2 (malformed ∷ supplementary ∷ malformed ∷ []) ≡ nothing
_ = refl

_ : seek 3 (malformed ∷ supplementary ∷ malformed ∷ []) ≡ just 5
_ = refl

-- This is a model of one line as a list of items. It does not prove that the
-- OxCaml index refines it: the line table and its binary search, the choice
-- and spacing of checkpoints, the binary search over checkpoint columns,
-- resource limits, and machine integers are covered by the executable tests
-- at every byte alignment. The line endings are modeled below.

------------------------------------------------------------------------
-- Line table

-- `create` reads the source as LF, CR, and other bytes. A CR followed by LF
-- is one ending. It first counts the lines to size `starts` and `ends`, then
-- fills them in a second walk. The model splits a source into a nonempty
-- list of lines, each with the ending that closed it; only the last line has
-- no ending.

data Symbol : Set where
  lf cr other : Symbol

data Ending : Set where
  none line-feed carriage crlf : Ending

record Line : Set where
  constructor line
  field
    body : List Symbol
    ending : Ending

data Lines : Set where
  last : List Symbol → Lines
  _⨾_ : Line → Lines → Lines

infixr 5 _⨾_

-- Add a byte to the first line.
extend : Symbol → Lines → Lines
extend symbol (last body) = last (symbol ∷ body)
extend symbol (line body ending ⨾ rest) = line (symbol ∷ body) ending ⨾ rest

-- Close an empty first line with an ending.
close : Ending → Lines → Lines
close ending rest = line [] ending ⨾ rest

split : List Symbol → Lines
split [] = last []
split (other ∷ rest) = extend other (split rest)
split (lf ∷ rest) = close line-feed (split rest)
split (cr ∷ lf ∷ rest) = close crlf (split rest)
split (cr ∷ []) = close carriage (split [])
split (cr ∷ other ∷ rest) = close carriage (split (other ∷ rest))
split (cr ∷ cr ∷ rest) = close carriage (split (cr ∷ rest))

-- The counting walk: one more line for each ending, CRLF counted once.
count : List Symbol → ℕ
count [] = 1
count (other ∷ rest) = count rest
count (lf ∷ rest) = suc (count rest)
count (cr ∷ lf ∷ rest) = suc (count rest)
count (cr ∷ []) = suc (count [])
count (cr ∷ other ∷ rest) = suc (count (other ∷ rest))
count (cr ∷ cr ∷ rest) = suc (count (cr ∷ rest))

size : Lines → ℕ
size (last body) = 1
size (first ⨾ rest) = suc (size rest)

size-extend : ∀ symbol table → size (extend symbol table) ≡ size table
size-extend symbol (last body) = refl
size-extend symbol (line body ending ⨾ rest) = refl

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl equality = equality

-- The second walk fills exactly as many lines as the first walk counted, so
-- every write to `starts` and `ends` stays inside the arrays.
split-count : ∀ source → size (split source) ≡ count source
split-count [] = refl
split-count (other ∷ rest) =
  trans (size-extend other (split rest)) (split-count rest)
split-count (lf ∷ rest) = cong suc (split-count rest)
split-count (cr ∷ lf ∷ rest) = cong suc (split-count rest)
split-count (cr ∷ []) = refl
split-count (cr ∷ other ∷ rest) = cong suc (split-count (other ∷ rest))
split-count (cr ∷ cr ∷ rest) = cong suc (split-count (cr ∷ rest))

-- Writing the lines back with their endings gives the source.
append : List Symbol → List Symbol → List Symbol
append [] right = right
append (head ∷ left) right = head ∷ append left right

spell : Ending → List Symbol
spell none = []
spell line-feed = lf ∷ []
spell carriage = cr ∷ []
spell crlf = cr ∷ lf ∷ []

join : Lines → List Symbol
join (last body) = body
join (line body ending ⨾ rest) = append body (append (spell ending) (join rest))

join-extend : ∀ symbol table → join (extend symbol table) ≡ symbol ∷ join table
join-extend symbol (last body) = refl
join-extend symbol (line body ending ⨾ rest) = refl

split-lossless : ∀ source → join (split source) ≡ source
split-lossless [] = refl
split-lossless (other ∷ rest) =
  trans (join-extend other (split rest)) (cong (other ∷_) (split-lossless rest))
split-lossless (lf ∷ rest) = cong (lf ∷_) (split-lossless rest)
split-lossless (cr ∷ lf ∷ rest) =
  cong (λ tail → cr ∷ lf ∷ tail) (split-lossless rest)
split-lossless (cr ∷ []) = refl
split-lossless (cr ∷ other ∷ rest) =
  cong (cr ∷_) (split-lossless (other ∷ rest))
split-lossless (cr ∷ cr ∷ rest) = cong (cr ∷_) (split-lossless (cr ∷ rest))

-- No line body contains an ending byte, so `position` never reports a
-- column that spans two lines.
data Plain : List Symbol → Set where
  [] : Plain []
  other∷_ : ∀ {rest} → Plain rest → Plain (other ∷ rest)

data Bodies : Lines → Set where
  last : ∀ {body} → Plain body → Bodies (last body)
  _⨾_ : ∀ {body ending rest} →
    Plain body → Bodies rest → Bodies (line body ending ⨾ rest)

bodies-extend : ∀ {table} → Bodies table → Bodies (extend other table)
bodies-extend (last plain) = last (other∷ plain)
bodies-extend (plain ⨾ rest) = (other∷ plain) ⨾ rest

split-plain : ∀ source → Bodies (split source)
split-plain [] = last []
split-plain (other ∷ rest) = bodies-extend (split-plain rest)
split-plain (lf ∷ rest) = [] ⨾ split-plain rest
split-plain (cr ∷ lf ∷ rest) = [] ⨾ split-plain rest
split-plain (cr ∷ []) = [] ⨾ last []
split-plain (cr ∷ other ∷ rest) = [] ⨾ split-plain (other ∷ rest)
split-plain (cr ∷ cr ∷ rest) = [] ⨾ split-plain (cr ∷ rest)

-- Every line except the last is closed by a real ending.
data Real : Ending → Set where
  line-feed : Real line-feed
  carriage : Real carriage
  crlf : Real crlf

data Closed : Lines → Set where
  last : ∀ {body} → Closed (last body)
  _⨾_ : ∀ {body ending rest} → Real ending → Closed rest →
    Closed (line body ending ⨾ rest)

closed-extend : ∀ {table} → Closed table → Closed (extend other table)
closed-extend last = last
closed-extend (real ⨾ rest) = real ⨾ rest

split-closed : ∀ source → Closed (split source)
split-closed [] = last
split-closed (other ∷ rest) = closed-extend (split-closed rest)
split-closed (lf ∷ rest) = line-feed ⨾ split-closed rest
split-closed (cr ∷ lf ∷ rest) = crlf ⨾ split-closed rest
split-closed (cr ∷ []) = carriage ⨾ last
split-closed (cr ∷ other ∷ rest) = carriage ⨾ split-closed (other ∷ rest)
split-closed (cr ∷ cr ∷ rest) = carriage ⨾ split-closed (cr ∷ rest)

-- The examples fix the CRLF choice. The model does not prove that `split` is
-- the only decomposition into plain bodies and real endings; it is not,
-- since CR then an empty LF-closed line also spells CRLF. The conformance
-- test in index_test.ml compares the native line starts with this split
-- for every source of up to six LF, CR, and other bytes.
_ : split (cr ∷ lf ∷ []) ≡ (line [] crlf ⨾ last [])
_ = refl

_ : split (lf ∷ cr ∷ []) ≡ (line [] line-feed ⨾ line [] carriage ⨾ last [])
_ = refl

_ : count (cr ∷ cr ∷ lf ∷ other ∷ []) ≡ 3
_ = refl

------------------------------------------------------------------------
-- The binary searches find the holding line

-- In terms of decoded starts, `position` finds the line of an offset with
--   while low < high do middle = low + (high - low) / 2;
--     if starts.(middle) <= offset then low := middle + 1 else high := middle
-- and takes line = low - 1; `resolve_offset` runs the same loop over the
-- checkpoint columns. The model searches any predicate that holds on a
-- prefix of the indices, with `/` taken from Agda's builtin `div-helper`,
-- which equals OCaml's `/` on the non-negative operands of the loop. It
-- proves that the loop stops after `high - low` probes at the end of the
-- prefix, and that for nondecreasing line starts with the first start at
-- zero the line found starts at or before the offset and the next line,
-- if any, starts after it. The arrays, the checkpoint walk, and machine
-- integers are not modelled; this is not a refinement proof of index.ml.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (div-helper) renaming (_-_ to _∸_; _<_ to _<ᵇ_)

infix 4 _≤_ _<_
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

data ⊥ : Set where

infixr 2 _×_
infixr 4 _,_
data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

<-irrefl : ∀ {n} → n < n → ⊥
<-irrefl (s≤s p) = <-irrefl p

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
≡-≤ {m} refl = ≤-refl m

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

-- The native midpoint lies in [low, high) for a non-empty range.
middle : ℕ → ℕ → ℕ
middle low high = low + div-helper 0 1 (high ∸ low) 1

div-bounded : ∀ k m n j → div-helper k m n j ≤ k + n
div-bounded k m zero j = ≡-≤ (sym (+-identityʳ k))
div-bounded k m (suc n) zero =
  ≤-trans (div-bounded (suc k) m n m) (≡-≤ (sym (+-suc k n)))
div-bounded k m (suc n) (suc j) =
  ≤-trans (≤-step (div-bounded k m n j)) (≡-≤ (sym (+-suc k n)))

middle-inside : ∀ low high → low < high →
  (low ≤ middle low high) × (middle low high < high)
middle-inside zero (suc high) inside = z≤n , half high
  where
  half : ∀ n → div-helper 0 1 (suc n) 1 < suc n
  half zero = s≤s z≤n
  half (suc n) = s≤s (div-bounded 1 1 n 1)
middle-inside (suc low) (suc high) (s≤s inside)
  with middle-inside low high inside
... | from , below = s≤s from , s≤s below

-- The loop, with fuel for its termination.
search : (ℕ → Bool) → (fuel low high : ℕ) → ℕ
search holds zero low high = low
search holds (suc fuel) low high with low <ᵇ high
... | false = low
... | true with holds (middle low high)
...   | true = search holds fuel (suc (middle low high)) high
...   | false = search holds fuel low (middle low high)

Prefix : (ℕ → Bool) → Set
Prefix holds = ∀ i j → i ≤ j → holds j ≡ true → holds i ≡ true

Before : (ℕ → Bool) → ℕ → Set
Before holds low = ∀ i → i < low → holds i ≡ true

From : (ℕ → Bool) → ℕ → ℕ → Set
From holds high size = ∀ i → high ≤ i → i < size → holds i ≡ false

<ᵇ-true : ∀ m n → (m <ᵇ n) ≡ true → m < n
<ᵇ-true zero (suc n) p = s≤s z≤n
<ᵇ-true (suc m) (suc n) p = s≤s (<ᵇ-true m n p)

<ᵇ-false : ∀ m n → (m <ᵇ n) ≡ false → n ≤ m
<ᵇ-false m zero p = z≤n
<ᵇ-false (suc m) (suc n) p = s≤s (<ᵇ-false m n p)

≤-antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
≤-antisym z≤n z≤n = refl
≤-antisym (s≤s p) (s≤s q) = cong suc (≤-antisym p q)

-- A probe that fails fails for every later index.
failed-from : ∀ holds → Prefix holds → ∀ probe {size} →
  holds probe ≡ false → From holds probe size
failed-from holds prefix probe failed i from within with holds i in found
... | false = refl
... | true with sym (prefix probe i from found)
...   | p = trans′ p failed
  where
  trans′ : ∀ {x y z : Bool} → x ≡ y → y ≡ z → x ≡ z
  trans′ refl q = q

≤-pred : ∀ {m n} → suc m ≤ suc n → m ≤ n
≤-pred (s≤s p) = p

∸-suc : ∀ {m n} → m < n → n ∸ m ≡ suc (n ∸ suc m)
∸-suc {zero} {suc n} (s≤s z≤n) = refl
∸-suc {suc m} {suc n} (s≤s p) = ∸-suc p

+-∸ : ∀ {m n} → m ≤ n → m + (n ∸ m) ≡ n
+-∸ {n = n} z≤n = refl
+-∸ (s≤s p) = cong suc (+-∸ p)

-- Fuel for the range: each probe leaves a strictly smaller range.
search-end : ∀ holds → Prefix holds → ∀ size fuel low high →
  high ∸ low ≤ fuel → low ≤ high → high ≤ size →
  Before holds low → From holds high size →
  Before holds (search holds fuel low high) ×
  From holds (search holds fuel low high) size
search-end holds prefix size zero low high spent ordered within before from =
  before , λ i above inside →
    from i (≤-trans (≡-≤ (sym (+-∸ ordered)))
      (≤-trans (plus spent) above)) inside
  where
  plus : ∀ {k} → k ≤ zero → low + k ≤ low
  plus z≤n = ≡-≤ (+-identityʳ low)
search-end holds prefix size (suc fuel) low high spent ordered within before from
  with low <ᵇ high in range
... | false =
  before , λ i above inside →
    from i (≤-trans (<ᵇ-false low high range) above) inside
... | true with middle-inside low high (<ᵇ-true low high range)
...   | from-low , below-high with holds (middle low high) in probe
...     | true =
  search-end holds prefix size fuel (suc (middle low high)) high
    (≤-pred (≤-trans (≡-≤ (sym (∸-suc below-high)))
      (≤-trans (shrink from-low) spent)))
    below-high within
    (λ i inside → case i inside)
    from
  where
  shrink : ∀ {a b c} → a ≤ b → c ∸ b ≤ c ∸ a
  shrink {zero} {b} {c} z≤n = minus c b
    where
    minus : ∀ c b → c ∸ b ≤ c
    minus c zero = ≤-refl c
    minus zero (suc b) = z≤n
    minus (suc c) (suc b) = ≤-step (minus c b)
  shrink {suc a} {suc b} {zero} (s≤s p) = z≤n
  shrink {suc a} {suc b} {suc c} (s≤s p) = shrink p
  case : ∀ i → i < suc (middle low high) → holds i ≡ true
  case i (s≤s at) = prefix i (middle low high) at probe
...     | false =
  search-end holds prefix size fuel low (middle low high)
    (≤-pred (≤-trans (narrow from-low below-high) spent))
    from-low (≤-trans (≤-step (≤-refl _)) (≤-trans below-high within))
    before
    (λ i above inside → failed-from holds prefix (middle low high) probe i above inside)
  where
  narrow : ∀ {a m h} → a ≤ m → m < h → m ∸ a < h ∸ a
  narrow {zero} {m} {suc h} z≤n (s≤s p) = s≤s p
  narrow {suc a} {suc m} {suc h} (s≤s p) (s≤s q) = narrow p q

-- The loop never leaves the range it started with.
search-bounded : ∀ holds fuel low high → low ≤ high →
  search holds fuel low high ≤ high
search-bounded holds zero low high ordered = ordered
search-bounded holds (suc fuel) low high ordered with low <ᵇ high in range
... | false = ordered
... | true with middle-inside low high (<ᵇ-true low high range)
...   | from-low , below-high with holds (middle low high)
...     | true = search-bounded holds fuel (suc (middle low high)) high below-high
...     | false =
  ≤-trans (search-bounded holds fuel low (middle low high) from-low)
    (≤-step′ below-high)
  where
  ≤-step′ : ∀ {m n} → suc m ≤ n → m ≤ n
  ≤-step′ below = ≤-trans (≤-step (≤-refl _)) below

-- Each stored boundary encodes the content end and the next line start.
-- Rounding down gives the end plus one. Rounding up gives the start.
halve : ℕ → ℕ
halve zero = zero
halve (suc zero) = zero
halve (suc (suc n)) = suc (halve n)

halve-even : ∀ n → halve (n + n) ≡ n
halve-even zero = refl
halve-even (suc n) rewrite +-suc n n | halve-even n = refl

halve-odd : ∀ n → halve (suc (n + n)) ≡ n
halve-odd zero = refl
halve-odd (suc n) rewrite +-suc n n | halve-odd n = refl

Decodes : ℕ → ℕ → Set
Decodes finish next =
  let boundary = suc (finish + next) in
  (halve boundary ≡ suc finish) × (halve (suc boundary) ≡ next)

single-byte-ending : ∀ n → Decodes n (suc n)
single-byte-ending n rewrite +-suc n n | halve-even n | halve-odd n = refl , refl

crlf-ending : ∀ n → Decodes n (suc (suc n))
crlf-ending n rewrite +-suc n (suc n) | +-suc n n | halve-even n | halve-odd n =
  refl , refl

-- Searching the encoded array gives the same test as comparing line starts.
before-boundary : ∀ b o → ((o + o) <ᵇ b) ≡ (o <ᵇ halve (suc b))
before-boundary zero zero = refl
before-boundary zero (suc o) = refl
before-boundary (suc b) zero = refl
before-boundary (suc zero) (suc o) = refl
before-boundary (suc (suc b)) (suc o) rewrite +-suc o o = before-boundary b o

-- `starts.(middle) <= offset` for decoded line starts.
not : Bool → Bool
not true = false
not false = true

started : (ℕ → ℕ) → ℕ → ℕ → Bool
started starts offset i = not (offset <ᵇ starts i)

started-≤ : ∀ start offset → not (offset <ᵇ start) ≡ true → start ≤ offset
started-≤ start offset p with offset <ᵇ start in before
started-≤ start offset refl | false = <ᵇ-false offset start before

≤-started : ∀ {start offset} → start ≤ offset → not (offset <ᵇ start) ≡ true
≤-started {start} {offset} below with offset <ᵇ start in before
... | false = refl
... | true = ⊥-elim (<-irrefl (≤-trans (<ᵇ-true offset start before) below))
  where
  ⊥-elim : ∀ {A : Set} → ⊥ → A
  ⊥-elim ()

started-false : ∀ start offset → not (offset <ᵇ start) ≡ false → offset < start
started-false start offset p with offset <ᵇ start in before
started-false start offset refl | true = <ᵇ-true offset start before

Nondecreasing : (ℕ → ℕ) → Set
Nondecreasing starts = ∀ i j → i ≤ j → starts i ≤ starts j

started-prefix : ∀ starts offset → Nondecreasing starts →
  Prefix (started starts offset)
started-prefix starts offset sorted i j ordered found =
  ≤-started (≤-trans (sorted i j ordered) (started-≤ (starts j) offset found))

-- The line found: it starts at or before the offset, and the next line, if
-- there is one, starts after it.
data Holding (starts : ℕ → ℕ) (offset size : ℕ) : ℕ → Set where
  holding : ∀ found → found < size → starts found ≤ offset →
    (suc found < size → offset < starts (suc found)) →
    Holding starts offset size (suc found)

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

nothing-before : ∀ {holds} → Before holds 0
nothing-before i ()

nothing-from : ∀ {holds} size → From holds size size
nothing-from size i above inside = ⊥-elim (<-irrefl (≤-trans inside above))

true≢false : true ≡ false → ⊥
true≢false ()

-- The lower bound never decreases, even if none of the probes succeeds.
search-from : ∀ holds fuel low high → low ≤ search holds fuel low high
search-from holds zero low high = ≤-refl low
search-from holds (suc fuel) low high with low <ᵇ high in range
... | false = ≤-refl low
... | true with middle-inside low high (<ᵇ-true low high range)
...   | from-low , below-high with holds (middle low high)
...     | true =
  ≤-trans (≤-step from-low) (search-from holds fuel (suc (middle low high)) high)
...     | false = search-from holds fuel low (middle low high)

first-block : ∀ holds size result → holds 0 ≡ true → 0 < size →
  From holds result size → 0 < result
first-block holds size zero first nonempty from =
  ⊥-elim (true≢false (trans (sym first) (from 0 z≤n nonempty)))
first-block holds size (suc result) first nonempty from = s≤s z≤n

-- The first line starts at checkpoint zero, whose column is zero. When the
-- columns are nondecreasing and the requested column is a natural number,
-- the search on the first line always has a predecessor in the array.
first-line-checkpoint : ∀ columns column size → Nondecreasing columns →
  columns 0 ≡ 0 → 0 < size → 0 < search (started columns column) size 0 size
first-line-checkpoint columns column size sorted first nonempty
  with search-end (started columns column) (started-prefix columns column sorted)
         size size 0 size (≤-refl size) z≤n (≤-refl size)
         nothing-before (nothing-from size)
... | before , from =
  first-block (started columns column) size (search (started columns column) size 0 size)
    (≤-started (≤-trans (≡-≤ first) z≤n)) nonempty from

holding-line : ∀ starts offset size result → starts 0 ≤ offset → 0 < size →
  result ≤ size → Before (started starts offset) result →
  From (started starts offset) result size → Holding starts offset size result
holding-line starts offset size zero first nonempty bounded before from =
  ⊥-elim (true≢false (trans (sym (≤-started first)) (from 0 z≤n nonempty)))
holding-line starts offset size (suc found) first nonempty bounded before from =
  holding found bounded
    (started-≤ (starts found) offset (before found (≤-refl (suc found))))
    (λ more → started-false (starts (suc found)) offset
      (from (suc found) (≤-refl (suc found)) more))

-- Both searches can skip the entry for the origin.
origin-before : ∀ starts offset → starts 0 ≡ 0 → Before (started starts offset) 1
origin-before starts offset first zero inside = ≤-started (≤-trans (≡-≤ first) z≤n)
origin-before starts offset first (suc i) (s≤s ())

-- With nondecreasing line starts and the first at zero, starting at one
-- returns one more than the line that holds the offset.
position-line : ∀ starts offset size → Nondecreasing starts →
  starts 0 ≡ 0 → 0 < size →
  Holding starts offset size (search (started starts offset) size 1 size)
position-line starts offset (suc n) sorted first nonempty
  with search-end (started starts offset) (started-prefix starts offset sorted)
         (suc n) (suc n) 1 (suc n) (≤-step (≤-refl n)) nonempty (≤-refl (suc n))
         (origin-before starts offset first) (nothing-from (suc n))
... | before , from =
  holding-line starts offset (suc n) (search (started starts offset) (suc n) 1 (suc n))
    (≤-trans (≡-≤ first) z≤n) nonempty
    (search-bounded (started starts offset) (suc n) 1 (suc n) nonempty) before from
