{-# OPTIONS --safe --without-K #-}

module library_name where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

data Order : Set where
  less equal greater : Order

compare-number : ℕ → ℕ → Order
compare-number zero zero = equal
compare-number zero (suc _) = less
compare-number (suc _) zero = greater
compare-number (suc m) (suc n) = compare-number m n

compare-parts : List ℕ → List ℕ → Order
compare-parts [] [] = equal
compare-parts [] (_ ∷ _) = less
compare-parts (_ ∷ _) [] = greater
compare-parts (m ∷ ms) (n ∷ ns) with compare-number m n
... | equal = compare-parts ms ns
... | other = other

-- A missing version is above every version.
compare-version : List ℕ → List ℕ → Order
compare-version [] [] = equal
compare-version [] (_ ∷ _) = greater
compare-version (_ ∷ _) [] = less
compare-version (m ∷ ms) (n ∷ ns) = compare-parts (m ∷ ms) (n ∷ ns)

unversioned-first : ∀ m ms → compare-version [] (m ∷ ms) ≡ greater
unversioned-first m ms = refl

number-equal : ∀ m n → compare-number m n ≡ equal → m ≡ n
number-equal zero zero _ = refl
number-equal (suc m) (suc n) same rewrite number-equal m n same = refl

parts-equal : ∀ ms ns → compare-parts ms ns ≡ equal → ms ≡ ns
parts-equal [] [] _ = refl
parts-equal (m ∷ ms) (n ∷ ns) same with compare-number m n in first
... | equal rewrite number-equal m n first | parts-equal ms ns same = refl

-- Two libraries only tie if they have the same version, so an ambiguity is
-- never between different ones.
tie : ∀ left right → compare-version left right ≡ equal → left ≡ right
tie [] [] _ = refl
tie (m ∷ ms) (n ∷ ns) same = parts-equal (m ∷ ms) (n ∷ ns) same
