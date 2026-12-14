{-# OPTIONS --safe --without-K #-}

-- A sign-up form validated field by field. Both checkers evaluate the
-- checks.
module validation.examples where

open import Agda.Builtin.Char using (Char; primCharToNat)
open import prelude.bool using (Bool; true; false; _∧_)
open import prelude.char using (is-digit)
open import prelude.equality using (_≡_; refl)
open import prelude.list using (List; []; _∷_)
open import prelude.logic using (Σ; _×_; _,_; fst)
open import prelude.maybe using (Maybe; nothing; just)
open import prelude.nat using (ℕ; zero; suc; _+_; _*_; _∸_)
open import prelude.string using (String; to-list)
open import validation.core using (Validation; failure; success; errors; map)
open import validation.validator using
  (Validator; check; both; _>=>_; each; non-empty; at-most)

data Problem : Set where
  empty-name long-name not-a-number : Problem

record Form : Set where
  constructor form
  field
    name : String
    age : String

decimal-digits : List Char → Maybe ℕ
decimal-digits [] = nothing
decimal-digits (c ∷ cs) = go (c ∷ cs) zero
  where
  go : List Char → ℕ → Maybe ℕ
  go [] n = just n
  go (d ∷ ds) n = digit (is-digit d)
    where
    digit : Bool → Maybe ℕ
    digit true = go ds (n * 10 + (primCharToNat d ∸ 48))
    digit false = nothing

number : Validator Problem String ℕ
number s = from (decimal-digits (to-list s))
  where
  from : Maybe ℕ → Validation Problem ℕ
  from (just n) = success n
  from nothing = failure not-a-number []

name-ok : Validator Problem String String
name-ok = check non-empty empty-name >=> λ n → map fst (check (at-most 20) long-name (fst n))

-- Both fields are checked, and every problem is reported.
sign-up : Validator Problem Form (String × ℕ)
sign-up = both (λ f → name-ok (Form.name f)) (λ f → number (Form.age f))

accepted : sign-up (form "Ada" "36") ≡ success ("Ada" , 36)
accepted = refl

both-wrong : errors (sign-up (form "" "thirty")) ≡ empty-name ∷ not-a-number ∷ []
both-wrong = refl

too-long : errors (sign-up (form "a name that is far too long" "7")) ≡ long-name ∷ []
too-long = refl

ages : errors (each number ("1" ∷ "x" ∷ "3" ∷ "y" ∷ [])) ≡
  not-a-number ∷ not-a-number ∷ []
ages = refl
