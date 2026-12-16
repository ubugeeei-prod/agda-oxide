{-# OPTIONS --safe --without-K #-}

module records_fields where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; nothing; just)
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)

-- Model the -1 sentinel as nothing. Only a field block updates the
-- boundary between restricted declarations and the rest of the module.
data Declaration : Set where
  fields other : Declaration

Position : Set
Position = Σ Nat (λ _ → Maybe Nat)

fold : Position → List Declaration → Position
fold state [] = state
fold (i , last) (fields ∷ rest) = fold (suc i , just i) rest
fold (i , last) (other ∷ rest) = fold (suc i , last) rest

scan : Nat → Maybe Nat → List Declaration → Maybe Nat
scan i last [] = last
scan i last (fields ∷ rest) = scan (suc i) (just i) rest
scan i last (other ∷ rest) = scan (suc i) last rest

same-boundary : ∀ i last ds → scan i last ds ≡ snd (fold (i , last) ds)
same-boundary i last [] = refl
same-boundary i last (fields ∷ rest) = same-boundary (suc i) (just i) rest
same-boundary i last (other ∷ rest) = same-boundary (suc i) last rest

no-fields : scan 0 nothing (other ∷ []) ≡ nothing
no-fields = refl

last-wins : scan 0 nothing (fields ∷ other ∷ fields ∷ other ∷ []) ≡ just 2
last-wins = refl

record CheckedPrefix (A : Set) : Set where
  field first : A

  keep : A → A
  keep x = x

  field law : keep first ≡ first

pack : ∀ {A : Set} → A → CheckedPrefix A
pack x = record { first = x ; law = refl }

pack-law : ∀ {A : Set} (x : A) → CheckedPrefix.law (pack x) ≡ refl
pack-law x = refl

-- A later field computes with the anonymous instance in its prefix.
record Action (A : Set) : Set where
  field act : A → A

module _ {A : Set} (action : Action A) where
  record Fixed : Set where
    open Action {{...}} using (act)
    instance
      _ : Action A
      _ = action
    field
      point : A
      fixed : act point ≡ point

  witness : (a : A) → Action.act action a ≡ a → Fixed
  witness a p = record { point = a ; fixed = p }
