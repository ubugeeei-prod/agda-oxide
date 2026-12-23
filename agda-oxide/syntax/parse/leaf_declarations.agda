{-# OPTIONS --safe --without-K #-}

module leaf_declarations where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

private
  variable
    A : Set

infixr 5 _++_

_++_ : List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-[] : (xs : List A) → xs ++ [] ≡ xs
++-[] [] = refl
++-[] (x ∷ xs) with xs ++ [] | ++-[] xs
... | _ | refl = refl

++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs with (xs ++ ys) ++ zs | ++-assoc xs ys zs
... | _ | refl = refl

reverse : List A → List A
reverse [] = []
reverse (x ∷ xs) = reverse xs ++ (x ∷ [])

-- The left side of a signature. A group is a dotted name or names in braces.
data Names (A : Set) : Set where
  name : A → Names A
  group : List (Names A) → Names A

mutual
  written : Names A → List A
  written (name x) = x ∷ []
  written (group inner) = all-written inner

  all-written : List (Names A) → List A
  all-written [] = []
  all-written (n ∷ ns) = written n ++ all-written ns

-- The parser adds each name to those before it, newest first.
mutual
  declared : List A → Names A → List A
  declared before (name x) = x ∷ before
  declared before (group inner) = all-declared before inner

  all-declared : List A → List (Names A) → List A
  all-declared before [] = before
  all-declared before (n ∷ ns) = all-declared (declared before n) ns

reverse-++ : (xs ys : List A) → reverse (xs ++ ys) ≡ reverse ys ++ reverse xs
reverse-++ [] ys with reverse ys ++ [] | ++-[] (reverse ys)
... | _ | refl = refl
reverse-++ (x ∷ xs) ys rewrite reverse-++ xs ys =
  ++-assoc (reverse ys) (reverse xs) (x ∷ [])

mutual
  declared-written : (before : List A) (n : Names A) →
                     declared before n ≡ reverse (written n) ++ before
  declared-written before (name x) = refl
  declared-written before (group inner) = all-declared-written before inner

  all-declared-written : (before : List A) (ns : List (Names A)) →
                         all-declared before ns ≡ reverse (all-written ns) ++ before
  all-declared-written before [] = refl
  all-declared-written before (n ∷ ns)
    rewrite all-declared-written (declared before n) ns
          | declared-written before n
          | reverse-++ (written n) (all-written ns) =
    sym (++-assoc (reverse (all-written ns)) (reverse (written n)) before)
    where
    sym : ∀ {x y : List _} → x ≡ y → y ≡ x
    sym refl = refl

reverse-reverse : (xs : List A) → reverse (reverse xs) ≡ xs
reverse-reverse [] = refl
reverse-reverse (x ∷ xs)
  rewrite reverse-++ (reverse xs) (x ∷ []) | reverse-reverse xs = refl

-- A signature declares the names in the order in which they are written.
in-order : (ns : List (Names A)) → reverse (all-declared [] ns) ≡ all-written ns
in-order ns
  rewrite all-declared-written [] ns | ++-[] (reverse (all-written ns)) =
  reverse-reverse (all-written ns)
