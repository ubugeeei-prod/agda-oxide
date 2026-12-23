{-# OPTIONS --safe --without-K #-}

module corpus_checkout where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- An index entry whose suffix is not selected is skipped. A selected entry is
-- a source of the fixture, or it refuses the whole listing.
data Entry : Set where
  other valid invalid : Entry

sources : List Entry → Maybe (List Entry)
sources [] = just []
sources (other ∷ entries) = sources entries
sources (invalid ∷ entries) = nothing
sources (valid ∷ entries) with sources entries
... | just files = just (valid ∷ files)
... | nothing = nothing

data _∈_ (entry : Entry) : List Entry → Set where
  here : ∀ {entries} → entry ∈ (entry ∷ entries)
  there : ∀ {first entries} → entry ∈ entries → entry ∈ (first ∷ entries)

-- An invalid entry is never dropped from the total: it refuses the listing.
invalid-refuses : ∀ {entries} → invalid ∈ entries → sources entries ≡ nothing
invalid-refuses here = refl
invalid-refuses (there {other} p) = invalid-refuses p
invalid-refuses (there {invalid} p) = refl
invalid-refuses (there {valid} p) rewrite invalid-refuses p = refl

-- Git's own answers and the parsing of an entry are covered by executable
-- cases.
