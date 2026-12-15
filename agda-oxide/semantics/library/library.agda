{-# OPTIONS --safe --without-K #-}

module library where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe)

open import builtin_types public using
  (+-∸-cancel; ∸-self; ==-refl; *-zeroˡ; literal-arithmetic)
open import builtin_scalars public using
  (escaped-character; escaped-string; string-gap; surrogate-string
  ; surrogate-character; wrap-character; character-code
  ; different-characters; unicode-upper; unicode-lower; unicode-is-lower
  ; unicode-letter; ascii-digit; unicode-space; unicode-line-separator
  ; ascii-bound; latin1-bound; unicode-printable; ascii-hex-digit
  ; show-unicode-character; show-newline-character
  ; show-apostrophe-character; show-empty-string; show-printable-string
  ; show-escaped-string; show-decimal-escape; show-control-escape
  ; empty-string-to-list; string-to-unicode-list; empty-string-from-list
  ; string-from-unicode-list; string-list-roundtrip; uncons-empty-string
  ; uncons-single-character; uncons-supplementary-character; suffix
  ; shared-suffix; append-suffix; compare-suffix; display-suffix
  ; list-from-suffix; append-number; same-string; show-integer-zero
  ; show-integer-negative; show-integer-limit; module Binary64)

-- The original lookup remains available when indexed placement exhausts its
-- budget. With an index for the same bindings, either choice gives one answer.
resolve : {Name Source : Set} →
  (Name → Maybe Source) → (Name → Maybe Source) → Bool → Name → Maybe Source
resolve original indexed false name = original name
resolve original indexed true name = indexed name

resolve-same : ∀ {Name Source : Set} (original indexed : Name → Maybe Source)
  available name → indexed name ≡ original name →
  resolve original indexed available name ≡ original name
resolve-same original indexed false name agrees = refl
resolve-same original indexed true name agrees = agrees
