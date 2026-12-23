{-# OPTIONS --safe --without-K #-}

module inferred_types where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)

-- Decision 3711. An inferred type can be stored as the call of a family
-- or as its unfolding. Both are the same type, so either is a correct
-- signature.
module SameType {Index : Set} (Family : Index → Set) (i : Index) where
  stored : Family i → Family i
  stored x = x

  unchanged : (x : Family i) → stored x ≡ x
  unchanged x = refl

-- Inference is not indifferent. A family that reads only a part of its
-- index has equal unfoldings at different indices, so the unfolding
-- cannot determine an omitted index. The argument of the call does.
module LostIndex where
  Index : Set
  Index = Σ Bool (λ _ → Bool)

  data Holds : Bool → Set where
    holds : Holds true

  Family : Index → Set
  Family i = Holds (fst i)

  left right : Index
  left = true , true
  right = true , false

  same-unfolding : Family left ≡ Family right
  same-unfolding = refl

  data ⊥ : Set where

  Code : Bool → Set
  Code true = ⊤
  Code false = ⊥

  subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  subst P refl p = p

  different-index : left ≡ right → ⊥
  different-index p = subst (λ i → Code (snd i)) p tt

  -- No function of the unfolding returns the index of every call.
  undetermined : (find : Set → Index) →
    ((i : Index) → find (Family i) ≡ i) → ⊥
  undetermined find correct = different-index (step
    (correct left) (correct right))
    where
    step : {x y z : Index} → x ≡ y → x ≡ z → y ≡ z
    step refl q = q
