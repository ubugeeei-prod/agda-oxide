{-# OPTIONS --safe --without-K #-}

module head_projections where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

module _ {Record Projection : Set}
         (record-of : Projection → Record)
         (is : Record → Projection → Bool)
         (sound : ∀ r p → is r p ≡ true → record-of p ≡ r) where
  -- The candidates of an overloaded projection that belong to the record of
  -- the principal argument.
  either : Bool → Projection → List Projection → List Projection
  either true p ps = p ∷ ps
  either false p ps = ps

  belonging : Record → List Projection → List Projection
  belonging r [] = []
  belonging r (p ∷ ps) = either (is r p) p (belonging r ps)

  only : List Projection → Maybe Projection
  only (p ∷ []) = just p
  only _ = nothing

  data All (r : Record) : List Projection → Set where
    [] : All r []
    _∷_ : ∀ {p ps} → record-of p ≡ r → All r ps → All r (p ∷ ps)

  belong : ∀ r ps → All r (belonging r ps)
  belong r [] = []
  belong r (p ∷ ps) = add (is r p) (sound r p) (belong r ps)
    where
    add : ∀ {ps} b → (b ≡ true → record-of p ≡ r) → All r ps →
      All r (either b p ps)
    add true proof rest = proof refl ∷ rest
    add false _ rest = rest

  -- The projection that is chosen is a field of that record.
  chosen : ∀ r ps {p} → All r ps → only ps ≡ just p → record-of p ≡ r
  chosen r (p ∷ []) (proof ∷ []) refl = proof
