{-# OPTIONS --safe --without-K #-}

module source where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A snapshot is an immutable sequence of bytes. No UTF-8 validity is assumed,
-- so every law holds for an arbitrary element type.

private
  variable
    A : Set

infixr 5 _++_

_++_ : List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : List A → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)

take : ℕ → List A → List A
take zero xs = []
take (suc n) [] = []
take (suc n) (x ∷ xs) = x ∷ take n xs

drop : ℕ → List A → List A
drop zero xs = xs
drop (suc n) [] = []
drop (suc n) (x ∷ xs) = drop n xs

------------------------------------------------------------------------
-- Cuts lose nothing

-- A snapshot's two sides reconstruct every byte, including invalid UTF-8.
take-++-drop : ∀ n (xs : List A) → take n xs ++ drop n xs ≡ xs
take-++-drop zero xs = refl
take-++-drop (suc n) [] = refl
take-++-drop (suc n) (x ∷ xs) rewrite take-++-drop n xs = refl

-- Cutting at the end of a prefix returns that prefix and what follows it.
take-length-++ : ∀ (xs ys : List A) → take (length xs) (xs ++ ys) ≡ xs
take-length-++ [] ys = refl
take-length-++ (x ∷ xs) ys rewrite take-length-++ xs ys = refl

drop-length-++ : ∀ (xs ys : List A) → drop (length xs) (xs ++ ys) ≡ ys
drop-length-++ [] ys = refl
drop-length-++ (x ∷ xs) ys = drop-length-++ xs ys

drop-length : ∀ (xs : List A) → drop (length xs) xs ≡ []
drop-length [] = refl
drop-length (x ∷ xs) = drop-length xs

++-identityʳ : ∀ (xs : List A) → xs ++ [] ≡ xs
++-identityʳ [] = refl
++-identityʳ (x ∷ xs) rewrite ++-identityʳ xs = refl

-- `slice` copies `size` bytes starting at `start`.
slice : ℕ → ℕ → List A → List A
slice start size xs = take size (drop start xs)

-- A slice is exactly the selected bytes, whatever surrounds them.
slice-++ : ∀ (before selected after : List A) →
  slice (length before) (length selected) (before ++ selected ++ after) ≡ selected
slice-++ before selected after
  rewrite drop-length-++ before (selected ++ after) = take-length-++ selected after

-- Any range partitions the snapshot into prefix, slice, and suffix.
slice-partition : ∀ start size (xs : List A) →
  take start xs ++ slice start size xs ++ drop size (drop start xs) ≡ xs
slice-partition start size xs
  rewrite take-++-drop size (drop start xs) = take-++-drop start xs

------------------------------------------------------------------------
-- Replacement

-- The reference the executable tests compare against: prefix, inserted bytes,
-- suffix. Out-of-range cuts saturate here; the implementation rejects them.
replace : ℕ → ℕ → List A → List A → List A
replace start removed inserted source =
  take start source ++ inserted ++ drop removed (drop start source)

-- Replacing a range changes that range only: the bytes before and after it
-- are preserved in place.
replace-splice : ∀ (before old new after : List A) →
  replace (length before) (length old) new (before ++ old ++ after)
    ≡ before ++ new ++ after
replace-splice before old new after
  rewrite take-length-++ before (old ++ after)
        | drop-length-++ before (old ++ after)
        | drop-length-++ old after = refl

-- Writing back the bytes already present changes nothing, which is why the
-- implementation may return the same snapshot for such an edit.
replace-same : ∀ (before old after : List A) →
  replace (length before) (length old) old (before ++ old ++ after)
    ≡ before ++ old ++ after
replace-same before old after = replace-splice before old old after

-- An edit is undone by replacing what it inserted with what it removed.
replace-undo : ∀ (before old new after : List A) →
  replace (length before) (length new) old
    (replace (length before) (length old) new (before ++ old ++ after))
    ≡ before ++ old ++ after
replace-undo before old new after
  rewrite replace-splice before old new after = replace-splice before new old after

-- Removing and inserting nothing is the identity at every position.
replace-no-op : ∀ start (source : List A) → replace start zero [] source ≡ source
replace-no-op start source = take-++-drop start source

-- Replacing the whole snapshot leaves only the inserted bytes.
replace-all : ∀ (inserted source : List A) →
  replace zero (length source) inserted source ≡ inserted
replace-all inserted source rewrite drop-length source = ++-identityʳ inserted

------------------------------------------------------------------------
-- The range check

infix 4 _≤_
infixl 6 _∸_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_∸_ : ℕ → ℕ → ℕ
m ∸ zero = m
zero ∸ suc n = zero
suc m ∸ suc n = m ∸ n

-- `contains` tests start ≤ n and size ≤ n ∸ start, never forming start + size,
-- which could overflow. The two tests accept exactly the ranges that fit.
contains⇒fits : ∀ {start n} size → start ≤ n → size ≤ n ∸ start → start + size ≤ n
contains⇒fits size z≤n q = q
contains⇒fits size (s≤s p) q = s≤s (contains⇒fits size p q)

fits⇒start : ∀ start {size n} → start + size ≤ n → start ≤ n
fits⇒start zero q = z≤n
fits⇒start (suc start) (s≤s q) = s≤s (fits⇒start start q)

fits⇒size : ∀ start {size n} → start + size ≤ n → size ≤ n ∸ start
fits⇒size zero q = q
fits⇒size (suc start) (s≤s q) = fits⇒size start q

------------------------------------------------------------------------
-- Comparison can consume a whole word of bytes at each step.

sym : ∀ {X : Set} {x y : X} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {X : Set} {x y z : X} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

append-≡ : ∀ {xs ys us vs : List A} → xs ≡ us → ys ≡ vs → xs ++ ys ≡ us ++ vs
append-≡ refl refl = refl

equal-after-cut : ∀ n (xs ys : List A) →
  take n xs ≡ take n ys → drop n xs ≡ drop n ys → xs ≡ ys
equal-after-cut n xs ys head tail =
  trans (sym (take-++-drop n xs))
    (trans (append-≡ head tail) (take-++-drop n ys))

-- These are laws of a sequence model. They do not prove that the OxCaml code
-- refines it. Executable tests compare valid slices and edits with the
-- take/insert/drop model and check rejection of invalid ranges separately.
-- They also check slice ownership, no-op snapshot identity and unaligned word
-- loads. They do not construct snapshots large enough to trigger `Too_large`.
