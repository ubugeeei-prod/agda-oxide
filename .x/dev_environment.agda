{-# OPTIONS --safe --without-K #-}

module dev_environment where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

module Record {A : Set} where
  -- What is stored of one variable of the development shell: its whole value,
  -- or the text that the shell put before the caller's value.
  data Recorded : Set where
    whole : List A → Recorded
    prefix : List A → Recorded

  -- The value that a later caller receives.
  resolve : Recorded → (caller : List A) → List A
  resolve (whole value) caller = value
  resolve (prefix added) caller = added ++ caller

  -- The caller whose shell was captured receives the shell's own value,
  -- however the variable is recorded.
  data Records : (shell caller : List A) → Recorded → Set where
    as-whole : ∀ {shell caller} → Records shell caller (whole shell)
    as-prefix : ∀ {added caller} →
      Records (added ++ caller) caller (prefix added)

  restores : ∀ {shell caller recorded} → Records shell caller recorded →
    resolve recorded caller ≡ shell
  restores as-whole = refl
  restores as-prefix = refl

  associative : ∀ (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  associative [] ys zs = refl
  associative (x ∷ xs) ys zs rewrite associative xs ys zs = refl

  -- A caller that extends its own value keeps the extension after the prefix.
  keeps-extension : ∀ (added extra caller : List A) →
    resolve (prefix added) (extra ++ caller) ≡ (added ++ extra) ++ caller
  keeps-extension added extra caller
    rewrite associative added extra caller = refl

-- Evaluating the flake, the cache file and the caller's empty values are
-- covered by the executable cases.
