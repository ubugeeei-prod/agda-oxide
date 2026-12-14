{-# OPTIONS --safe --without-K #-}

module navigate where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of how navigation replies choose what to show. The occurrence
-- lookup is abstract here; navigation.agda specifies it. navigate_test.ml
-- checks the native replies through the protocol. This model does not
-- prove that implementation.

module Cursor {Occurrence : Set} (find : Nat → Maybe Occurrence) where

  -- An editor cursor right after a name still names it.
  at-cursor : Nat → Maybe Occurrence
  at-cursor o with find o
  ... | just found = just found
  at-cursor zero | nothing = nothing
  at-cursor (suc o) | nothing = find o

  -- A name under the cursor wins over the one before it.
  under-cursor : ∀ o x → find o ≡ just x → at-cursor o ≡ just x
  under-cursor o x p with find o
  under-cursor o x refl | just .x = refl

  -- Otherwise the byte before the cursor decides.
  after-name : ∀ o → find (suc o) ≡ nothing → at-cursor (suc o) ≡ find o
  after-name o p with find (suc o)
  after-name o refl | nothing = refl

  -- Before the first byte there is nothing else to try.
  at-start : find zero ≡ nothing → at-cursor zero ≡ nothing
  at-start p with find zero
  at-start refl | nothing = refl

-- Where a declaration site is shown: an embedded module under its own URI
-- scheme, the requesting document itself, another local file, or nowhere
-- when the path has no file URI.
data Path : Set where
  builtin : Nat → Path
  this-document : Path
  file : Nat → Path
  unnamed : Path

data Target : Set where
  builtin-document : Nat → Target
  requesting-document : Target
  file-document : Nat → Target

target : Path → Maybe Target
target (builtin name) = just (builtin-document name)
target this-document = just requesting-document
target (file path) = just (file-document path)
target unnamed = nothing

-- An embedded module is always opened as its read-only document.
builtin-target : ∀ name → target (builtin name) ≡ just (builtin-document name)
builtin-target name = refl

-- A declaration in the requesting document stays in that document.
local-target : target this-document ≡ just requesting-document
local-target = refl

-- Only a path without a URI gives no location.
no-location : ∀ p → target p ≡ nothing → p ≡ unnamed
no-location unnamed refl = refl
