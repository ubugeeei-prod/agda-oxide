{-# OPTIONS --safe --without-K #-}

module input_table where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of the generated record encoding: a record is a key followed by
-- its candidates, each preceded by a separator, and the record ends with a
-- terminator. Neither marker occurs in a key or candidate, so reading up to
-- the next marker gives back a field. The generator rejects a field that
-- contains a marker; input_test.ml checks the decoded native table.

data Symbol (Char : Set) : Set where
  plain : Char → Symbol Char
  separator : Symbol Char
  terminator : Symbol Char

module Encoding {Char : Set} where

  _++_ : List (Symbol Char) → List (Symbol Char) → List (Symbol Char)
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  plain-field : List Char → List (Symbol Char)
  plain-field [] = []
  plain-field (c ∷ cs) = plain c ∷ plain-field cs

  data Marker : Symbol Char → Set where
    at-separator : Marker separator
    at-terminator : Marker terminator

  data Split : Set where
    split : List Char → List (Symbol Char) → Split

  prepend : Char → Split → Split
  prepend c (split f after) = split (c ∷ f) after

  -- Read plain characters up to the first marker.
  read-field : List (Symbol Char) → Split
  read-field [] = split [] []
  read-field (plain c ∷ rest) = prepend c (read-field rest)
  read-field (separator ∷ rest) = split [] (separator ∷ rest)
  read-field (terminator ∷ rest) = split [] (terminator ∷ rest)

  -- A field is read back whole, stopping at the marker that follows it.
  read-back : ∀ f m rest → Marker m →
              read-field (plain-field f ++ (m ∷ rest)) ≡ split f (m ∷ rest)
  read-back [] .separator rest at-separator = refl
  read-back [] .terminator rest at-terminator = refl
  read-back (c ∷ f) m rest marker
    rewrite read-back f m rest marker = refl
