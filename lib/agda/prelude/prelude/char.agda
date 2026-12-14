{-# OPTIONS --safe --without-K #-}

-- Characters: decidable equality and the classes that text processing needs.
module prelude.char where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Char public
  using (Char; primCharEquality; primCharToNat; primNatToChar)
open import Agda.Builtin.Char.Properties using (primCharToNatInjective)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (_<_; _+_)
open import prelude.bool using (_∧_; _∨_; not)
open import prelude.decidable using (Dec; yes; no; DecEq)
open import prelude.equality using (cong)
open import prelude.nat using (_≟ℕ_; _==ℕ_; ==ℕ-sound; ==ℕ-refl)

infix 4 _==ᶜ_ _≟ᶜ_

-- Boolean equality of code points. Unlike `primCharEquality`, it comes
-- with a soundness proof.
_==ᶜ_ : Char → Char → Bool
c ==ᶜ d = primCharToNat c ==ℕ primCharToNat d

==ᶜ-sound : ∀ c d → (c ==ᶜ d) ≡ true → c ≡ d
==ᶜ-sound c d p =
  primCharToNatInjective c d (==ℕ-sound (primCharToNat c) (primCharToNat d) p)

==ᶜ-refl : ∀ c → (c ==ᶜ c) ≡ true
==ᶜ-refl c = ==ℕ-refl (primCharToNat c)

_≟ᶜ_ : DecEq Char
c ≟ᶜ d with primCharToNat c ≟ℕ primCharToNat d
... | yes p = yes (primCharToNatInjective c d p)
... | no ¬p = no (λ q → ¬p (cong primCharToNat q))

-- The code point of a character lies in a closed range.
in-range : Char → Char → Char → Bool
in-range lo hi c =
  not (primCharToNat c < primCharToNat lo) ∧
  not (primCharToNat hi < primCharToNat c)

is-digit : Char → Bool
is-digit = in-range '0' '9'

is-lower : Char → Bool
is-lower = in-range 'a' 'z'

is-upper : Char → Bool
is-upper = in-range 'A' 'Z'

is-alpha : Char → Bool
is-alpha c = is-lower c ∨ is-upper c

is-alphanumeric : Char → Bool
is-alphanumeric c = is-alpha c ∨ is-digit c

-- A space or a tab.
is-blank : Char → Bool
is-blank c = (c ==ᶜ ' ') ∨ (c ==ᶜ '\t')

-- Any ASCII whitespace character.
is-space : Char → Bool
is-space c =
  is-blank c ∨ (c ==ᶜ '\n') ∨ (c ==ᶜ '\r') ∨ (c ==ᶜ '\f') ∨ (c ==ᶜ '\v')

-- ASCII punctuation as CommonMark defines it.
is-punctuation : Char → Bool
is-punctuation c =
  in-range '!' '/' c ∨ in-range ':' '@' c ∨ in-range '[' '`' c ∨
  in-range '{' '~' c

-- The lower-case form of an ASCII letter; other characters are unchanged.
to-lower : Char → Char
to-lower c with is-upper c
... | true = primNatToChar (primCharToNat c + 32)
... | false = c
