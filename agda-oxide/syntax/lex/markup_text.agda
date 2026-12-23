{-# OPTIONS --safe --without-K #-}

module markup_text where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

data Byte : Set where
  blank ink : Byte

data First : Set where
  first later : First

data Last : Set where
  last earlier : Last

trim-leading : List Byte → List Byte
trim-leading [] = []
trim-leading (blank ∷ bytes) = trim-leading bytes
trim-leading (ink ∷ bytes) = ink ∷ bytes

-- Keep a blank only when something is left after it.
keep : Byte → List Byte → List Byte
keep blank [] = []
keep blank (byte ∷ bytes) = blank ∷ byte ∷ bytes
keep ink bytes = ink ∷ bytes

trim-trailing : List Byte → List Byte
trim-trailing [] = []
trim-trailing (byte ∷ bytes) = keep byte (trim-trailing bytes)

-- The first line keeps its leading blanks and the last its trailing ones.
trim : First → Last → List Byte → List Byte
trim first last bytes = bytes
trim first earlier bytes = trim-trailing bytes
trim later last bytes = trim-leading bytes
trim later earlier bytes = trim-trailing (trim-leading bytes)

-- Text on one line is never trimmed.
one-line : ∀ bytes → trim first last bytes ≡ bytes
one-line bytes = refl

inks : List Byte → List Byte
inks [] = []
inks (blank ∷ bytes) = inks bytes
inks (ink ∷ bytes) = ink ∷ inks bytes

leading-inks : ∀ bytes → inks (trim-leading bytes) ≡ inks bytes
leading-inks [] = refl
leading-inks (blank ∷ bytes) = leading-inks bytes
leading-inks (ink ∷ bytes) = refl

keep-inks : ∀ byte bytes → inks (keep byte bytes) ≡ inks (byte ∷ bytes)
keep-inks blank [] = refl
keep-inks blank (byte ∷ bytes) = refl
keep-inks ink bytes = refl

trailing-inks : ∀ bytes → inks (trim-trailing bytes) ≡ inks bytes
trailing-inks [] = refl
trailing-inks (blank ∷ bytes)
  rewrite keep-inks blank (trim-trailing bytes) = trailing-inks bytes
trailing-inks (ink ∷ bytes) rewrite trailing-inks bytes = refl

-- Trimming a line removes blanks and nothing else.
trim-inks : ∀ start end bytes → inks (trim start end bytes) ≡ inks bytes
trim-inks first last bytes = refl
trim-inks first earlier bytes = trailing-inks bytes
trim-inks later last bytes = leading-inks bytes
trim-inks later earlier bytes
  rewrite trailing-inks (trim-leading bytes) = leading-inks bytes

_ : trim later earlier (blank ∷ ink ∷ blank ∷ ink ∷ blank ∷ []) ≡
    ink ∷ blank ∷ ink ∷ []
_ = refl
