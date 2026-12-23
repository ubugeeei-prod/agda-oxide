{-# OPTIONS --safe --without-K #-}

module instances_search where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

-- A goal is settled outright, needs further goals, or has no candidate.
data Goal : Set where
  settled : Goal
  needs : Goal → Goal → Goal
  missing : Goal

_&&_ : Bool → Bool → Bool
true && b = b
false && _ = false

-- The search stops when its depth is exhausted.
found : ℕ → Goal → Bool
found zero _ = false
found (suc depth) settled = true
found (suc depth) (needs a b) = found depth a && found depth b
found (suc depth) missing = false

-- A larger limit finds whatever a smaller one did.
deeper : ∀ depth goal → found depth goal ≡ true →
         found (suc depth) goal ≡ true
deeper zero goal ()
deeper (suc depth) settled _ = refl
deeper (suc depth) missing ()
deeper (suc depth) (needs a b) eq with found depth a in first
deeper (suc depth) (needs a b) () | false
... | true rewrite deeper depth a first | deeper depth b eq = refl

-- A goal under hidden binders is searched below them, and the evidence is
-- abstracted over the binders again.
abstracted : {A : Set} {B : A → Set} → ((x : A) → B x) → {x : A} → B x
abstracted body {x} = body x
