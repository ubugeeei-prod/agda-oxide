{-# OPTIONS --safe --without-K #-}

module recovery where

open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of the blanking that error recovery checks again. A failed
-- declaration's bytes become spaces except its line breaks, so every byte
-- keeps its position and every line its number: the errors and names of a
-- further check are positions in the original source. recovery_test.ml
-- checks the recovery on sources. This model does not prove that
-- implementation.

newline : Nat
newline = 10

space : Nat
space = 32

-- One byte, blanked when [b] holds.
blank-byte : Bool → Nat → Nat
blank-byte true c with c == newline
... | true = c
... | false = space
blank-byte false c = c

-- Blank the bytes whose positions [inside] selects, from position [i].
blank : (Nat → Bool) → Nat → List Nat → List Nat
blank inside i [] = []
blank inside i (c ∷ cs) = blank-byte (inside i) c ∷ blank inside (suc i) cs

length : List Nat → Nat
length [] = zero
length (_ ∷ cs) = suc (length cs)

cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
cong-suc refl = refl

-- Blanking keeps the length, so every later byte keeps its position.
same-length : ∀ inside i cs → length (blank inside i cs) ≡ length cs
same-length inside i [] = refl
same-length inside i (c ∷ cs) = cong-suc (same-length inside (suc i) cs)

-- Pairs of bytes that are line breaks together.
data Lines : List Nat → List Nat → Set where
  [] : Lines [] []
  _∷_ : ∀ {c d cs ds} → (c == newline) ≡ (d == newline) →
    Lines cs ds → Lines (c ∷ cs) (d ∷ ds)

space-not-newline : (space == newline) ≡ false
space-not-newline = refl

keeps-break : ∀ b c → (c == newline) ≡ (blank-byte b c == newline)
keeps-break false c = refl
keeps-break true c with c == newline in is-break
... | true = sym is-break
  where
    sym : ∀ {x y : Bool} → x ≡ y → y ≡ x
    sym refl = refl
... | false = refl

-- Every byte is a line break exactly when it was one, so lines keep their
-- numbers and their starts.
same-lines : ∀ inside i cs → Lines cs (blank inside i cs)
same-lines inside i [] = []
same-lines inside i (c ∷ cs) =
  keeps-break (inside i) c ∷ same-lines inside (suc i) cs

-- Bytes outside the blanked declarations are unchanged.
outside : ∀ c → blank-byte false c ≡ c
outside c = refl
