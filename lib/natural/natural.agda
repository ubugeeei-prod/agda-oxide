{-# OPTIONS --safe --without-K #-}

-- The canonical encoding of natural.ml. A value is its base-256 digits.
-- natural.ml stores them most significant first; this model lists them
-- least significant first, so the leading zeros of the implementation are
-- the trailing zeros here. Trimming them keeps the value, yields the
-- canonical form, and leaves a canonical list unchanged. Zero is the empty
-- list. Exactness of the arithmetic is tested against Nat128, whose
-- algorithms nat128.agda models.
module natural where

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

decode : List ℕ → ℕ
decode [] = 0
decode (d ∷ ds) = d + 256 * decode ds

-- Prepend a digit to a trimmed rest without creating a final zero.
cons : ℕ → List ℕ → List ℕ
cons zero [] = []
cons (suc d) [] = suc d ∷ []
cons d (r ∷ rs) = d ∷ r ∷ rs

trim : List ℕ → List ℕ
trim [] = []
trim (d ∷ ds) = cons d (trim ds)

-- The most significant digit, the last one listed, is not zero.
data Canonical : List ℕ → Set where
  nil : Canonical []
  top : ∀ d → Canonical (suc d ∷ [])
  more : ∀ d r rs → Canonical (r ∷ rs) → Canonical (d ∷ r ∷ rs)

decode-cons : ∀ d r → decode (cons d r) ≡ d + 256 * decode r
decode-cons zero [] = refl
decode-cons (suc d) [] = refl
decode-cons zero (r ∷ rs) = refl
decode-cons (suc d) (r ∷ rs) = refl

trim-decode : ∀ ds → decode (trim ds) ≡ decode ds
trim-decode [] = refl
trim-decode (d ∷ ds) rewrite decode-cons d (trim ds) | trim-decode ds = refl

cons-canonical : ∀ d r → Canonical r → Canonical (cons d r)
cons-canonical zero [] nil = nil
cons-canonical (suc d) [] nil = top d
cons-canonical zero (r ∷ rs) c = more zero r rs c
cons-canonical (suc d) (r ∷ rs) c = more (suc d) r rs c

trim-canonical : ∀ ds → Canonical (trim ds)
trim-canonical [] = nil
trim-canonical (d ∷ ds) = cons-canonical d (trim ds) (trim-canonical ds)

trim-canonical-identity : ∀ {ds} → Canonical ds → trim ds ≡ ds
trim-canonical-identity nil = refl
trim-canonical-identity (top d) = refl
trim-canonical-identity (more zero r rs c) rewrite trim-canonical-identity c = refl
trim-canonical-identity (more (suc d) r rs c) rewrite trim-canonical-identity c = refl

-- Zero has exactly the empty encoding among canonical lists.
shifted-zero : ∀ n → 256 * n ≡ 0 → n ≡ 0
shifted-zero zero _ = refl
shifted-zero (suc n) ()

zero-empty : ∀ {ds} → Canonical ds → decode ds ≡ 0 → ds ≡ []
zero-empty nil _ = refl
zero-empty (top d) ()
zero-empty (more zero r rs c) p with zero-empty c (shifted-zero (decode (r ∷ rs)) p)
... | ()
zero-empty (more (suc d) r rs c) ()
