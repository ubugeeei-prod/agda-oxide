{-# OPTIONS --safe --without-K #-}

-- Selections: ranges with an anchor and a head, as many as there are
-- cursors. A set of selections is kept ascending and without overlaps;
-- touching or overlapping ranges merge, as in CodeMirror and Monaco.
--
-- Every loop here is a tail call, so ten thousand cursors do not grow the
-- JavaScript stack.
module editor.selection where

open import Agda.Builtin.Equality using (_≡_; refl)
open import prelude.bool using (Bool; true; false)
open import prelude.list using (List; []; _∷_; _++_; reverse; length; concat)
open import prelude.nat using (ℕ; zero; suc; _+_; _∸_; _<ᵇ_; _≤ᵇ_; _==ℕ_)
open import editor.units using (larger; smaller)
open import editor.change using (Bias; before; after)

record Range : Set where
  constructor range
  field
    anchor : ℕ
    head : ℕ

cursor : ℕ → Range
cursor p = range p p

start : Range → ℕ
start (range a h) = smaller a h

end : Range → ℕ
end (range a h) = larger a h

empty? : Range → Bool
empty? (range a h) = a ==ℕ h

----------------------------------------------------------------------
-- Mapping offsets through a replacement

-- The offset p after `removed` units at i were replaced by `inserted`
-- units. Offsets inside or at the end of the replaced range go to its start
-- (`before`) or to the end of the inserted text (`after`).
shift : Bias → ℕ → ℕ → ℕ → ℕ → ℕ
shift b i removed inserted p with p <ᵇ i
... | true = p
... | false with i + removed <ᵇ p
...   | true = (p ∸ removed) + inserted
...   | false = settle b
  where
  settle : Bias → ℕ
  settle before = i
  settle after = i + inserted

-- A cursor follows text inserted at it; a range keeps its ends outside
-- text inserted at them.
shift-range : ℕ → ℕ → ℕ → Range → Range
shift-range i removed inserted (range a h) with a ==ℕ h
... | true = cursor (shift after i removed inserted h)
... | false with a <ᵇ h
...   | true = range (shift after i removed inserted a) (shift before i removed inserted h)
...   | false = range (shift before i removed inserted a) (shift after i removed inserted h)

----------------------------------------------------------------------
-- Normalizing

private
  count : List Range → ℕ → ℕ
  count [] n = n
  count (x ∷ xs) n = count xs (suc n)

  reverse-onto : List Range → List Range → List Range
  reverse-onto [] acc = acc
  reverse-onto (y ∷ ys) acc = reverse-onto ys (y ∷ acc)

  -- The fuel is the number of ranges left in both lists.
  merge-into : ℕ → List Range → List Range → List Range → List Range
  pick : ℕ → Bool → Range → List Range → Range → List Range → List Range → List Range

  merge-into fuel [] ys acc = reverse-onto ys acc
  merge-into fuel (x ∷ xs) [] acc = reverse-onto (x ∷ xs) acc
  merge-into zero (x ∷ xs) (y ∷ ys) acc = reverse-onto ys (reverse-onto xs (y ∷ x ∷ acc))
  merge-into (suc fuel) (x ∷ xs) (y ∷ ys) acc = pick fuel (start y <ᵇ start x) x xs y ys acc

  pick fuel true x xs y ys acc = merge-into fuel (x ∷ xs) ys (y ∷ acc)
  pick fuel false x xs y ys acc = merge-into fuel xs (y ∷ ys) (x ∷ acc)

  -- Merge two ascending lists.
  merge : List Range → List Range → List Range
  merge xs ys = reverse (merge-into (count xs (count ys 0)) xs ys [])

  pass : List (List Range) → List (List Range) → List (List Range)
  pass [] acc = acc
  pass (x ∷ []) acc = x ∷ acc
  pass (x ∷ y ∷ rest) acc = pass rest (merge x y ∷ acc)

  singletons : List Range → List (List Range) → List (List Range)
  singletons [] acc = acc
  singletons (x ∷ xs) acc = singletons xs ((x ∷ []) ∷ acc)

  -- Each pass halves the number of runs, so the length is enough fuel.
  passes : ℕ → List (List Range) → List Range
  passes fuel [] = []
  passes fuel (run ∷ []) = run
  passes zero runs = concat runs
  passes (suc fuel) runs = passes fuel (pass runs [])

-- Ascending by start: a bottom-up merge sort.
sort : List Range → List Range
sort xs = passes (count xs 0) (singletons xs [])

private
  -- Join b into the open range acc, which starts no later.
  join : Range → Range → Range
  join acc b with start acc ==ℕ end acc | start b ==ℕ end b
  ... | true | true = acc
  ... | _ | _ = range (start acc) (larger (end acc) (end b))

  coalesce : Range → List Range → List Range → List Range
  coalesce acc [] out = reverse (acc ∷ out)
  coalesce acc (b ∷ bs) out with start b ≤ᵇ end acc
  ... | true = coalesce (join acc b) bs out
  ... | false = coalesce b bs (acc ∷ out)

-- Ascending, with overlapping and touching ranges merged.
normalize : List Range → List Range
normalize xs with sort xs
... | [] = []
... | x ∷ sorted = coalesce x sorted []

----------------------------------------------------------------------
-- Moving

-- Collapse each range to one end.
collapse : Bias → Range → Range
collapse before r = cursor (start r)
collapse after r = cursor (end r)
