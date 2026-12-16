{-# OPTIONS --safe --without-K #-}

module case_split where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of the clauses a case split writes: one per combination of the
-- split variables' patterns, so their number is the product of the
-- pattern counts. Dropping the clauses a check shows empty never adds a
-- clause, and keeps them all when it would drop every one.
-- case_split_test.ml checks the native clauses; this model does not prove
-- them.

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

map : {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

concat-map : {A B : Set} → (A → List B) → List A → List B
concat-map f [] = []
concat-map f (x ∷ xs) = f x ++ concat-map f xs

length : {A : Set} → List A → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)

expand : {P : Set} → List (List P) → List (List P)
expand [] = [] ∷ []
expand (patterns ∷ rest) =
  concat-map (λ p → map (λ tail → p ∷ tail) (expand rest)) patterns

product : {P : Set} → List (List P) → Nat
product [] = suc zero
product (patterns ∷ rest) = length patterns * product rest

length-++ : {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ [] ys = refl
length-++ (x ∷ xs) ys rewrite length-++ xs ys = refl

length-map : {A B : Set} (f : A → B) (xs : List A) → length (map f xs) ≡ length xs
length-map f [] = refl
length-map f (x ∷ xs) rewrite length-map f xs = refl

-- Each pattern of the first variable contributes one clause per
-- combination of the rest.
length-concat : {A B : Set} (g : A → List B) (n : Nat) →
                (∀ a → length (g a) ≡ n) →
                ∀ xs → length (concat-map g xs) ≡ length xs * n
length-concat g n same [] = refl
length-concat g n same (x ∷ xs)
  rewrite length-++ (g x) (concat-map g xs) | same x | length-concat g n same xs =
  refl

clauses : {P : Set} (splits : List (List P)) → length (expand splits) ≡ product splits
clauses [] = refl
clauses (patterns ∷ rest) =
  length-concat (λ p → map (λ tail → p ∷ tail) (expand rest)) (product rest)
    (λ p → trans (length-map (λ tail → p ∷ tail) (expand rest)) (clauses rest))
    patterns
  where
    trans : {a b c : Nat} → a ≡ b → b ≡ c → a ≡ c
    trans refl q = q

-- Clauses shown empty are dropped, unless every clause is.
data Bool : Set where
  false true : Bool

filter : {A : Set} → (A → Bool) → List A → List A
filter p [] = []
filter p (x ∷ xs) with p x
... | true = filter p xs
... | false = x ∷ filter p xs

kept : {A : Set} → (A → Bool) → List A → List A
kept p xs with filter p xs
... | [] = xs
... | y ∷ ys = y ∷ ys

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

filter-shrinks : {A : Set} (p : A → Bool) (xs : List A) →
                 length (filter p xs) ≤ length xs
filter-shrinks p [] = z≤n
filter-shrinks p (x ∷ xs) with p x
... | true = ≤-step (filter-shrinks p xs)
... | false = s≤s (filter-shrinks p xs)

kept-shrinks : {A : Set} (p : A → Bool) (xs : List A) →
               length (kept p xs) ≤ length xs
kept-shrinks p xs with filter p xs | filter-shrinks p xs
... | [] | _ = ≤-refl (length xs)
... | y ∷ ys | q = q

