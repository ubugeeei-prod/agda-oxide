{-# OPTIONS --safe --without-K #-}

-- Three-way comparison, lexicographic order on lists, and stable sorting.
module prelude.ordering where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import prelude.equality using (cong; trans)
open import prelude.list using (length)

data Ordering : Set where
  less equal greater : Ordering

compare-ℕ : ℕ → ℕ → Ordering
compare-ℕ zero zero = equal
compare-ℕ zero (suc n) = less
compare-ℕ (suc m) zero = greater
compare-ℕ (suc m) (suc n) = compare-ℕ m n

compare-char : Char → Char → Ordering
compare-char c d = compare-ℕ (primCharToNat c) (primCharToNat d)

-- Lexicographic order: a proper prefix comes first.
compare-list : ∀ {a} {A : Set a} → (A → A → Ordering) →
  List A → List A → Ordering
compare-list cmp [] [] = equal
compare-list cmp [] (y ∷ ys) = less
compare-list cmp (x ∷ xs) [] = greater
compare-list cmp (x ∷ xs) (y ∷ ys) with cmp x y
... | equal = compare-list cmp xs ys
... | other = other

-- Not greater: the first argument may come before the second.
before : Ordering → Bool
before greater = false
before _ = true

compare-ℕ-refl : ∀ n → compare-ℕ n n ≡ equal
compare-ℕ-refl zero = refl
compare-ℕ-refl (suc n) = compare-ℕ-refl n

-- Insertion into a sorted list before the first element that is not less.
insert-by : ∀ {a} {A : Set a} → (A → A → Ordering) → A → List A → List A
insert-by cmp x [] = x ∷ []
insert-by cmp x (y ∷ ys) with cmp x y
... | greater = y ∷ insert-by cmp x ys
... | _ = x ∷ y ∷ ys

-- Stable insertion sort. Equal elements keep their input order.
sort-by : ∀ {a} {A : Set a} → (A → A → Ordering) → List A → List A
sort-by cmp [] = []
sort-by cmp (x ∷ xs) = insert-by cmp x (sort-by cmp xs)

length-insert-by : ∀ {a} {A : Set a} (cmp : A → A → Ordering) x ys →
  length (insert-by cmp x ys) ≡ suc (length ys)
length-insert-by cmp x [] = refl
length-insert-by cmp x (y ∷ ys) with cmp x y
... | less = refl
... | equal = refl
... | greater = cong suc (length-insert-by cmp x ys)

length-sort-by : ∀ {a} {A : Set a} (cmp : A → A → Ordering) xs →
  length (sort-by cmp xs) ≡ length xs
length-sort-by cmp [] = refl
length-sort-by cmp (x ∷ xs) =
  trans (length-insert-by cmp x (sort-by cmp xs))
    (cong suc (length-sort-by cmp xs))
