{-# OPTIONS --safe --without-K #-}

module unify_glue where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- On a face the extent is total or empty. Model a point of Glue by its image
-- and, only where the extent is total, a side that the map sends to it.
data Holds : Bool → Set where
  holds : Holds true

module _ {Side Carrier : Set} (map : Side → Carrier) where
  Glue : Bool → Set
  Glue extent =
    Σ Carrier λ image → (o : Holds extent) → Σ Side λ side → map side ≡ image

  unglue : ∀ {extent} → Glue extent → Carrier
  unglue = fst

  -- Where the extent is total the side alone gives the image,
  total : (point : Glue true) →
    map (fst (snd point holds)) ≡ unglue point
  total point = snd (snd point holds)

  -- so two points with the same side have the same image.
  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

  same-image : (left right : Glue true) →
    fst (snd left holds) ≡ fst (snd right holds) → unglue left ≡ unglue right
  same-image left right sides =
    trans (sym (total left)) (trans (cong map sides) (total right))

  -- Where the extent is empty there is no side to compare.
  no-side : (point : Glue false) → Holds false → Side
  no-side point ()

  empty : Carrier → Glue false
  empty image = image , λ ()

  unglue-empty : ∀ image → unglue (empty image) ≡ image
  unglue-empty image = refl
