{-# OPTIONS --safe --without-K #-}

module corpus where

open import Agda.Builtin.Nat using (suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import corpus_collect public
  using (Outcome; accepted; rejected; incomplete; classify
        ; acceptance-requires-success-record; rejection-requires-source-status)

incomplete-count : List Outcome → ℕ
incomplete-count [] = 0
incomplete-count (accepted ∷ rows) = incomplete-count rows
incomplete-count (rejected ∷ rows) = incomplete-count rows
incomplete-count (incomplete ∷ rows) = suc (incomplete-count rows)

data Complete : List Outcome → Set where
  empty : Complete []
  accepts : ∀ {rows} → Complete rows → Complete (accepted ∷ rows)
  rejects : ∀ {rows} → Complete rows → Complete (rejected ∷ rows)

zero-incomplete : ∀ rows → incomplete-count rows ≡ 0 → Complete rows
zero-incomplete [] refl = empty
zero-incomplete (accepted ∷ rows) proof = accepts (zero-incomplete rows proof)
zero-incomplete (rejected ∷ rows) proof = rejects (zero-incomplete rows proof)
zero-incomplete (incomplete ∷ rows) ()

-- The native cases exercise Git scope, output evidence, and process status.
