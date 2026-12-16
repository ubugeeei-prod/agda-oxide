{-# OPTIONS --safe --without-K #-}
module declaration_cut where

-- A model of the cut in declaration_cut.ml and of the verdict fill.ml
-- draws from it. A document is a list of declarations, checked in order;
-- `checks` is the checker's verdict on a prefix, and `Sequential` the
-- assumption that a document checks only if each of its prefixes does
-- (a declaration's verdict depends on nothing after it). The cut keeps
-- the declarations up to the end of the goal's unit.
--
-- The proofs show that a declaration-scoped fill was accepted by the
-- checker on the prefix, and that under the assumption the edited
-- document's prefix up to the cut agrees with that verdict: no later
-- declaration can make the fill's own declaration fail. They do not cover
-- the parser, the unit boundaries, or the checker.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

take : ∀ {A : Set} → Nat → List A → List A
take zero xs = []
take (suc n) [] = []
take (suc n) (x ∷ xs) = x ∷ take n xs

data _⊑_ {A : Set} : List A → List A → Set where
  done : ∀ {ys} → [] ⊑ ys
  keep : ∀ {x xs ys} → xs ⊑ ys → (x ∷ xs) ⊑ (x ∷ ys)

take-prefix : ∀ {A : Set} n (xs : List A) → take n xs ⊑ xs
take-prefix zero xs = done
take-prefix (suc n) [] = done
take-prefix (suc n) (x ∷ xs) = keep (take-prefix n xs)

module Verdict {Declaration : Set} (checks : List Declaration → Bool) where

  -- A checker is sequential when every prefix of a document it accepts
  -- is accepted too.
  Sequential : Set
  Sequential = ∀ {xs ys} → xs ⊑ ys → checks ys ≡ true → checks xs ≡ true

  -- The scope fill.ml reports.
  data Scope : Set where
    document    : Scope
    declaration : Scope

  -- `verdict edited cut late same`: the whole document checks, or it fails
  -- with an error after the cut (`late`) that the document without the
  -- fill reports too (`same`), and the prefix up to the cut checks.
  data Verdict : Set where
    fill   : Scope → Verdict
    refuse : Verdict

  decide-scoped : Bool → Bool → Bool → Verdict
  decide-scoped true true true = fill declaration
  decide-scoped late same prefix = refuse

  decide : List Declaration → Nat → Bool → Bool → Verdict
  decide-whole : List Declaration → Nat → Bool → Bool → Bool → Verdict

  decide edited cut late same = decide-whole edited cut late same (checks edited)

  decide-whole edited cut late same true = fill document
  decide-whole edited cut late same false =
    decide-scoped late same (checks (take cut edited))

  -- A declaration-scoped fill: the prefix up to the cut checks.
  scoped-prefix : ∀ edited cut late same →
                  decide edited cut late same ≡ fill declaration →
                  checks (take cut edited) ≡ true
  scoped-prefix edited cut late same verdict with checks edited
  ... | true with verdict
  ...   | ()
  scoped-prefix edited cut late same verdict | false
    with checks (take cut edited) in prefix
  ... | true = refl
  ... | false with late | same | verdict
  ...   | true | true | ()
  ...   | true | false | ()
  ...   | false | _ | ()

  -- A whole-document fill: under a sequential checker its prefix up to the
  -- cut checks as well, so both scopes promise the same of the fill's own
  -- declaration.
  whole-prefix : Sequential → ∀ edited cut late same →
                 decide edited cut late same ≡ fill document →
                 checks (take cut edited) ≡ true
  whole-prefix sequential edited cut late same verdict with checks edited in whole
  ... | true = sequential (take-prefix cut edited) whole
  ... | false with checks (take cut edited)
  ...   | true = refl
  ...   | false with late | same | verdict
  ...     | true | true | ()
  ...     | true | false | ()
  ...     | false | _ | ()
