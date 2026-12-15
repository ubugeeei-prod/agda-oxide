{-# OPTIONS --safe --without-K #-}

module index_columns where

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
-- at every byte alignment. The line table is modeled in index.agda.
