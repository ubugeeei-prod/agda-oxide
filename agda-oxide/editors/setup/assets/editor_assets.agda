{-# OPTIONS --safe --without-K #-}

module editor_assets where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The generated module carries the build's editor assets. Setup compares
-- the digest recorded at installation with the build's digest; equal
-- digests mean the installed files need no update, and any other value
-- means the installation came from another build.
data Digest : Set where
  digest : Bool → Bool → Digest

same-bit : Bool → Bool → Bool
same-bit true true = true
same-bit false false = true
same-bit _ _ = false

same : Digest → Digest → Bool
same (digest a b) (digest c d) with same-bit a c
... | true = same-bit b d
... | false = false

data Installation : Set where
  current outdated : Installation

installation : Digest → Digest → Installation
installation recorded built with same recorded built
... | true = current
... | false = outdated

-- An installation from the build's own assets is current.
own-assets-current : ∀ d → installation d d ≡ current
own-assets-current (digest true true) = refl
own-assets-current (digest true false) = refl
own-assets-current (digest false true) = refl
own-assets-current (digest false false) = refl
