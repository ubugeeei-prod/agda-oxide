{-# OPTIONS --safe --without-K #-}

-- A model of the two judgements docs_run.ml makes: a built page is equal
-- to its reference only when its headings, links and text all are, and a
-- built path is written only when no segment climbs out of the output
-- directory. It is a proof about this model; the native tests check the
-- executable.
module docs_run where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

data Verdict : Set where
  equal differs : Verdict

_∧_ : Bool → Bool → Bool
true ∧ b = b
false ∧ b = false

verdict : Bool → Bool → Bool → Verdict
verdict true true true = equal
verdict _ _ _ = differs

record Agree (headings links text : Bool) : Set where
  field
    headings-agree : headings ≡ true
    links-agree : links ≡ true
    text-agrees : text ≡ true

equal-agrees : ∀ h l t → verdict h l t ≡ equal → Agree h l t
equal-agrees true true true refl = record { headings-agree = refl ; links-agree = refl ; text-agrees = refl }
equal-agrees true true false ()
equal-agrees true false t ()
equal-agrees false l t ()

data Segment : Set where
  up : Segment
  name : Segment

safe : List Segment → Bool
safe [] = true
safe (up ∷ ss) = false
safe (name ∷ ss) = safe ss

data Below : List Segment → Set where
  [] : Below []
  _∷_ : ∀ {ss} → Below ss → Below (name ∷ ss)

safe-below : ∀ ss → safe ss ≡ true → Below ss
safe-below [] refl = []
safe-below (up ∷ ss) ()
safe-below (name ∷ ss) p = _∷_ (safe-below ss p)
