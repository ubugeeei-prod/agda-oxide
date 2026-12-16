{-# OPTIONS --safe --without-K #-}

module delimiters where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- A name part can close the operator that awaits it and can also begin
-- another operator. The resolver lets an application argument take such a
-- part only after every other reading has failed. The model checks that
-- the test finds exactly the candidates without a leading hole whose
-- first part has that spelling.
module Opening (Spelling : Set) (_≟_ : Spelling → Spelling → Bool) where

  record Candidate : Set where
    constructor candidate
    field
      leading : Bool
      first : Spelling

  not : Bool → Bool
  not true = false
  not false = true

  _∧_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ _ = false

  _∨_ : Bool → Bool → Bool
  true ∨ _ = true
  false ∨ b = b

  opens : Spelling → Candidate → Bool
  opens s (candidate leading first) = not leading ∧ (first ≟ s)

  opens-closed : Spelling → List Candidate → Bool
  opens-closed s [] = false
  opens-closed s (c ∷ cs) = opens s c ∨ opens-closed s cs

  data Any (s : Spelling) : List Candidate → Set where
    here : ∀ {c cs} → opens s c ≡ true → Any s (c ∷ cs)
    there : ∀ {c cs} → Any s cs → Any s (c ∷ cs)

  sound : ∀ s cs → opens-closed s cs ≡ true → Any s cs
  sound s [] ()
  sound s (c ∷ cs) p with opens s c in found
  ... | true = here found
  ... | false = there (sound s cs p)

  complete : ∀ s cs → Any s cs → opens-closed s cs ≡ true
  complete s (c ∷ cs) (here p) rewrite p = refl
  complete s (c ∷ cs) (there p) with opens s c
  ... | true = refl
  ... | false = complete s cs p

  -- A leading candidate never begins an argument.
  leading-closes : ∀ s first → opens s (candidate true first) ≡ false
  leading-closes s first = refl
