{-# OPTIONS --safe --without-K #-}

module session_entities where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- What a name stands for, and what a declaration makes it stand for.
data Kind : Set where
  defines constructs projects : Kind

-- Constructors may share a name, and so may fields.
shares : Kind → Kind → Bool
shares constructs constructs = true
shares projects projects = true
shares _ _ = false

shared : Maybe Kind → Kind → Bool
shared nothing _ = false
shared (just found) naming = shares found naming

-- Only names of one kind are shared, whichever came first.
shares-same : ∀ a b → shares a b ≡ true → a ≡ b
shares-same constructs constructs refl = refl
shares-same projects projects refl = refl

shares-sym : ∀ a b → shares a b ≡ shares b a
shares-sym defines defines = refl
shares-sym defines constructs = refl
shares-sym defines projects = refl
shares-sym constructs defines = refl
shares-sym constructs constructs = refl
shares-sym constructs projects = refl
shares-sym projects defines = refl
shares-sym projects constructs = refl
shares-sym projects projects = refl
