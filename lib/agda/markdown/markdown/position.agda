{-# OPTIONS --safe --without-K #-}

-- Source positions. Every character of the input is located once, and the
-- parser builds each span from the located characters it consumes, so it
-- never invents a position. Positions are bounded by the input length by
-- construction.
module markdown.position where

open import Agda.Builtin.Char using (Char)
open import prelude.bool using (Bool; true; false)
open import prelude.char using (_==ᶜ_)
open import prelude.list using (List; []; _∷_; length; map)
open import prelude.nat using (ℕ; zero; suc; _+_; _<_; _≤_; s≤s; ≤-trans; ≤-refl; m≤m+n; +-suc)
open import prelude.equality using (subst; cong)
open import prelude.logic using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- An mdast point: one-based line and column, zero-based offset, all
-- counted in characters.
record Point : Set where
  constructor point
  field
    line : ℕ
    column : ℕ
    offset : ℕ

-- A character together with where it came from.
record Located (P : Set) : Set where
  constructor located
  field
    char : Char
    at : P

-- The first and the last character a node covers. Every node covers at
-- least one character, so a span always has both.
record Span (P : Set) : Set where
  constructor span
  field
    first : P
    last : P

chars : ∀ {P} → List (Located P) → List Char
chars = map Located.char

-- A point whose offset lies inside an input of `n` characters.
record Position (n : ℕ) : Set where
  constructor position
  field
    place : Point
    -- Delayed behind `⊤`, so that compiled code, which evaluates eagerly,
    -- never builds the proof.
    bound : ⊤ → Point.offset place < n

------------------------------------------------------------------------
-- Locating the characters of an input

private
  here : ∀ {o k n} → o + suc k ≤ n → o < n
  here {o} {k} {n} p = ≤-trans (s≤s (m≤m+n o k)) (subst (_≤ n) (+-suc o k) p)

  next : ∀ {o k n} → o + suc k ≤ n → suc o + k ≤ n
  next {o} {k} {n} p = subst (_≤ n) (+-suc o k) p

-- The invariant is delayed as the bound is.
locate-from : (n line column offset : ℕ) (cs : List Char) →
  (⊤ → offset + length cs ≤ n) → List (Located (Position n))
-- The characters after one, on a new line when it is a line feed.
locate-after : (n line column offset : ℕ) (cs : List Char) →
  (⊤ → offset + length cs ≤ n) → Bool → List (Located (Position n))

locate-from n l c o [] p = []
locate-from n l c o (x ∷ xs) p =
  located x (position (point l c o) (λ u → here (p u))) ∷
  locate-after n l c (suc o) xs (λ u → next (p u)) (x ==ᶜ '\n')

locate-after n l c o xs p true = locate-from n (suc l) 1 o xs p
locate-after n l c o xs p false = locate-from n l (suc c) o xs p

-- Each character of the input with its bounded position.
locate : (cs : List Char) → List (Located (Position (length cs)))
locate cs = locate-from (length cs) 1 1 0 cs (λ _ → ≤-refl)

forget : ∀ {n} → Position n → Point
forget = Position.place
