{-# OPTIONS --safe --without-K #-}

module literals where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import tokens using
  (_≤_; z≤n; s≤s; ≤-trans; ≤-refl; m≤n⇒m≤1+n)

-- `Literals.string` writes the decoded text to a buffer of the size of the
-- body. A piece of a body is a run of plain bytes, which is copied, or an
-- escape. An escape reads a backslash and at least one more byte.
data Piece : Set where
  plain : Nat → Piece
  escape : (more written : Nat) → Piece

read-bytes : Piece → Nat
read-bytes (plain count) = count
read-bytes (escape more written) = suc (suc more)

written-bytes : Piece → Nat
written-bytes (plain count) = count
written-bytes (escape more written) = written

-- No escape writes more bytes than it reads: a named or one-letter escape
-- writes one byte, and a code point below 0x80, 0x800, 0x10000 or 0x110000
-- needs enough digits for the one to four bytes of its UTF-8.
data Fits : Piece → Set where
  copies : ∀ {count} → Fits (plain count)
  shrinks : ∀ {more written} → written ≤ suc (suc more) →
    Fits (escape more written)

data AllFit : List Piece → Set where
  [] : AllFit []
  _∷_ : ∀ {piece pieces} → Fits piece → AllFit pieces →
    AllFit (piece ∷ pieces)

total : (Piece → Nat) → List Piece → Nat
total size [] = zero
total size (piece ∷ pieces) = size piece + total size pieces

+-monoˡ : ∀ {m n} k → m ≤ n → m + k ≤ n + k
+-monoˡ {n = n} k z≤n = above n
  where
  above : ∀ n → k ≤ n + k
  above zero = ≤-refl k
  above (suc n) = m≤n⇒m≤1+n (above n)
+-monoˡ k (s≤s below) = s≤s (+-monoˡ k below)

+-monoʳ : ∀ k {m n} → m ≤ n → k + m ≤ k + n
+-monoʳ zero below = below
+-monoʳ (suc k) below = s≤s (+-monoʳ k below)

piece-fits : ∀ {piece} → Fits piece → written-bytes piece ≤ read-bytes piece
piece-fits (copies {count}) = ≤-refl count
piece-fits (shrinks below) = below

-- So the decoded text always fits the buffer.
decoded-fits : ∀ {pieces} → AllFit pieces →
  total written-bytes pieces ≤ total read-bytes pieces
decoded-fits [] = z≤n
decoded-fits (_∷_ {piece} {pieces} fits rest) =
  ≤-trans (+-monoˡ (total written-bytes pieces) (piece-fits fits))
    (+-monoʳ (read-bytes piece) (decoded-fits rest))

-- A character literal holds exactly one scalar. `nothing` stands for a
-- zero-width escape such as [\&].
data Character : Set where
  accepted : Nat → Character
  rejected : Character

character-after : Nat → List (Maybe Nat) → Character
character-after found [] = accepted found
character-after found (nothing ∷ rest) = character-after found rest
character-after found (just _ ∷ rest) = rejected

character : List (Maybe Nat) → Character
character [] = rejected
character (nothing ∷ rest) = character rest
character (just scalar ∷ rest) = character-after scalar rest

scalars : List (Maybe Nat) → List Nat
scalars [] = []
scalars (nothing ∷ rest) = scalars rest
scalars (just scalar ∷ rest) = scalar ∷ scalars rest

no-more : ∀ {scalar} found body →
  character-after found body ≡ accepted scalar →
  (found ∷ scalars body) ≡ (scalar ∷ [])
no-more found [] refl = refl
no-more found (nothing ∷ rest) read = no-more found rest read
no-more found (just _ ∷ rest) ()

character-sound : ∀ {scalar} body →
  character body ≡ accepted scalar → scalars body ≡ scalar ∷ []
character-sound [] ()
character-sound (nothing ∷ rest) read = character-sound rest read
character-sound (just scalar ∷ rest) read = no-more scalar rest read

_ : character (nothing ∷ just 97 ∷ nothing ∷ []) ≡ accepted 97
_ = refl
