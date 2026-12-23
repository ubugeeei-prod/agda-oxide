{-# OPTIONS --safe --without-K #-}

module clause_waits where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- A clause gives one pattern for each argument. A pattern names its
-- argument or splits it, and a domain is known or still open.
data Pattern : Set where
  name split : Pattern

data Domain : Set where
  known open-domain : Domain

waits-at : Pattern → Domain → Bool
waits-at split open-domain = true
waits-at _ _ = false

or : Bool → Bool → Bool
or true _ = true
or false b = b

waits : List Pattern → List Domain → Bool
waits (p ∷ ps) (d ∷ ds) = or (waits-at p d) (waits ps ds)
waits _ _ = false

data AllNames : List Pattern → Set where
  [] : AllNames []
  name∷_ : ∀ {ps} → AllNames ps → AllNames (name ∷ ps)

data AllKnown : List Domain → Set where
  [] : AllKnown []
  known∷_ : ∀ {ds} → AllKnown ds → AllKnown (known ∷ ds)

-- A clause that only binds variables is checked now, whatever is open,
names-never-wait : ∀ {ps} → AllNames ps → ∀ ds → waits ps ds ≡ false
names-never-wait [] ds = refl
names-never-wait (name∷ ps) [] = refl
names-never-wait (name∷ ps) (_ ∷ ds) = names-never-wait ps ds

-- and once every domain is known no clause waits.
known-never-waits : ∀ ps {ds} → AllKnown ds → waits ps ds ≡ false
known-never-waits [] ds = refl
known-never-waits (_ ∷ _) [] = refl
known-never-waits (name ∷ ps) (known∷ ds) = known-never-waits ps ds
known-never-waits (split ∷ ps) (known∷ ds) = known-never-waits ps ds
