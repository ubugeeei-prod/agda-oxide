-- Induction on lists.
--
-- A property of every list is proved like a recursive function on lists:
-- split on the list, prove the `[]` case directly, and use the recursive
-- call, the induction hypothesis, in the `x ∷ xs` case.

module list_induction where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

infixr 5 _++_

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : {A : Set} → List A → Nat
length [] = 0
length (x ∷ xs) = suc (length xs)

map : {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

-- 1. `[] ++ ys` computes to `ys`: no induction needed.
++-identityˡ : {A : Set} (ys : List A) → [] ++ ys ≡ ys
++-identityˡ ys = ?

-- 2. `xs ++ []` does not compute. Split on `xs`; for `x ∷ xs` use the
--    recursive call under `cong (_∷_ x)`.
++-identityʳ : {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-identityʳ xs = {! xs !}

-- 3. Associativity of append, by induction on the first list.
++-assoc : {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc xs ys zs = {! xs !}

-- 4. The length of an append is the sum of the lengths.
length-++ : {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ xs ys = {! xs !}

-- 5. `map` preserves length.
length-map : {A B : Set} (f : A → B) (xs : List A) → length (map f xs) ≡ length xs
length-map f xs = {! xs !}
