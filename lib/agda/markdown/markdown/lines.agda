{-# OPTIONS --safe --without-K #-}

-- Lines of located characters and the scanning helpers that the block and
-- inline parsers share. Every function here only removes, regroups or
-- inspects located characters; none creates one.
module markdown.lines where

open import Agda.Builtin.Char using (Char)
open import prelude.bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import prelude.char using (_==ᶜ_; is-blank)
open import prelude.list using (List; []; _∷_; _++_; reverse; length; map)
open import prelude.logic using (_×_; _,_)
open import prelude.maybe using (Maybe; just; nothing)
open import prelude.nat using (ℕ; zero; suc; _+_; _∸_)
open import markdown.position using (Located; located; Span; span)

-- One line: its characters without the line ending, then the ending ('\n'
-- or "\r\n"), which the last line of an input may lack.
record Line (P : Set) : Set where
  constructor line
  field
    content : List (Located P)
    ending : List (Located P)

module _ {P : Set} where

  is : Char → Located P → Bool
  is c x = Located.char x ==ᶜ c

  blank : Located P → Bool
  blank x = is-blank (Located.char x)

  ----------------------------------------------------------------------
  -- Splitting an input into lines

  private
    cut : List (Located P) → Located P → Line P
    cut [] n = line [] (n ∷ [])
    cut (r ∷ acc) n =
      if is '\r' r then line (reverse acc) (r ∷ n ∷ [])
      else line (reverse (r ∷ acc)) (n ∷ [])

    collect : List (Located P) → List (Located P) → List (Line P)
    collect [] [] = []
    collect (a ∷ acc) [] = line (reverse (a ∷ acc)) [] ∷ []
    collect acc (x ∷ xs) with is '\n' x
    ... | true = cut acc x ∷ collect [] xs
    ... | false = collect (x ∷ acc) xs

  -- A final line ending does not start another line.
  split-lines : List (Located P) → List (Line P)
  split-lines = collect []

  ----------------------------------------------------------------------
  -- Scanning

  push : Located P → List (Located P) × List (Located P) →
    List (Located P) × List (Located P)
  push x (ys , zs) = x ∷ ys , zs

  -- The longest prefix whose characters pass a test, and the rest.
  span-while : (Located P → Bool) → List (Located P) →
    List (Located P) × List (Located P)
  span-while p [] = [] , []
  span-while p (x ∷ xs) with p x
  ... | true = push x (span-while p xs)
  ... | false = [] , x ∷ xs

  drop-while : (Located P → Bool) → List (Located P) → List (Located P)
  drop-while p [] = []
  drop-while p (x ∷ xs) with p x
  ... | true = drop-while p xs
  ... | false = x ∷ xs

  -- Indentation in columns. A tab counts as four.
  indentation : List (Located P) → ℕ
  indentation [] = 0
  indentation (x ∷ xs) with is ' ' x | is '\t' x
  ... | true | _ = suc (indentation xs)
  ... | false | true = 4 + indentation xs
  ... | false | false = 0

  -- Remove up to `k` columns of leading blanks.
  unindent : ℕ → List (Located P) → List (Located P)
  unindent zero xs = xs
  unindent (suc k) [] = []
  unindent (suc k) (x ∷ xs) with is ' ' x | is '\t' x
  ... | true | _ = unindent k xs
  ... | false | true = unindent (k ∸ 3) xs
  ... | false | false = x ∷ xs

  trim-start : List (Located P) → List (Located P)
  trim-start = drop-while blank

  trim-end : List (Located P) → List (Located P)
  trim-end xs = reverse (drop-while blank (reverse xs))

  trim : List (Located P) → List (Located P)
  trim xs = trim-end (trim-start xs)

  is-blank-line : List (Located P) → Bool
  is-blank-line [] = true
  is-blank-line (x ∷ xs) = blank x ∧ is-blank-line xs

  first-of : List (Located P) → Maybe (Located P)
  first-of [] = nothing
  first-of (x ∷ xs) = just x

  last-of : Located P → List (Located P) → Located P
  last-of x [] = x
  last-of x (y ∷ ys) = last-of y ys

  span-of : Located P → List (Located P) → Span P
  span-of x xs = span (Located.at x) (Located.at (last-of x xs))

  -- Whether the characters start with the given text.
  starts-with : List Char → List (Located P) → Bool
  starts-with [] xs = true
  starts-with (c ∷ cs) [] = false
  starts-with (c ∷ cs) (x ∷ xs) = is c x ∧ starts-with cs xs

  head-is : Char → List (Located P) → Bool
  head-is c [] = false
  head-is c (x ∷ xs) = is c x

  count : Char → List (Located P) → ℕ
  count c [] = 0
  count c (x ∷ xs) with is c x
  ... | true = suc (count c xs)
  ... | false = 0

  take : ℕ → List (Located P) → List (Located P)
  take zero xs = []
  take (suc n) [] = []
  take (suc n) (x ∷ xs) = x ∷ take n xs

  drop : ℕ → List (Located P) → List (Located P)
  drop zero xs = xs
  drop (suc n) [] = []
  drop (suc n) (x ∷ xs) = drop n xs
