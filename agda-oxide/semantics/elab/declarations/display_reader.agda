{-# OPTIONS --safe --without-K #-}

module display_reader where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A form is a list of names and other symbols. Reading takes the names at
-- its head, and refuses more of them than a limit.

data Token (Name Symbol : Set) : Set where
  name : Name → Token Name Symbol
  symbol : Symbol → Token Name Symbol

module _ {Name Symbol : Set} where

  Form : Set
  Form = List (Token Name Symbol)

  record Read : Set where
    constructor _then_
    field
      taken : List Name
      rest : Form

  prepend : Name → Maybe Read → Maybe Read
  prepend n nothing = nothing
  prepend n (just (taken then rest)) = just ((n ∷ taken) then rest)

  names : ℕ → Form → Maybe Read
  names limit [] = just ([] then [])
  names limit (symbol s ∷ rest) = just ([] then (symbol s ∷ rest))
  names zero (name n ∷ rest) = nothing
  names (suc limit) (name n ∷ rest) = prepend n (names limit rest)

  written : Read → Form
  written ([] then rest) = rest
  written ((n ∷ taken) then rest) = name n ∷ written (taken then rest)

  data Within : ℕ → List Name → Set where
    none : ∀ {limit} → Within limit []
    more : ∀ {limit n taken} → Within limit taken → Within (suc limit) (n ∷ taken)

  record Sound (limit : ℕ) (form : Form) (result : Read) : Set where
    constructor sound
    field
      keeps-form : written result ≡ form
      keeps-limit : Within limit (Read.taken result)

  -- A successful read splits the form and stays within the limit.
  names-sound : ∀ limit form {result} → names limit form ≡ just result →
    Sound limit form result
  names-sound limit [] refl = sound refl none
  names-sound limit (symbol s ∷ rest) refl = sound refl none
  names-sound zero (name n ∷ rest) ()
  names-sound (suc limit) (name n ∷ rest) eq
    with names limit rest | names-sound limit rest
  names-sound (suc limit) (name n ∷ rest) ()
    | nothing | _
  names-sound (suc limit) (name n ∷ rest) refl
    | just (taken then after) | previous with previous refl
  ... | sound refl within = sound refl (more within)

-- Blanks, comments, and qualified names are covered by the executable cases.
