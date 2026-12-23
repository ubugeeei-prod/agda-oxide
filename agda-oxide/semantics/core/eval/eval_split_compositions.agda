{-# OPTIONS --safe --without-K #-}

module eval_split_compositions where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- Model a composition at one vertex of its face. It reads the final wall
-- where the face holds and an arbitrary filler elsewhere.
module MappedComposition where
  compose : {A : Set} → Bool → (wall filler : A) → A
  compose true wall filler = wall
  compose false wall filler = filler

  -- A function with a constant motive maps over the walls and the filler.
  mapped : {A B : Set} (f : A → B) (face : Bool) (wall filler : A) →
           f (compose face wall filler) ≡ compose face (f wall) (f filler)
  mapped f true wall filler = refl
  mapped f false wall filler = refl

  -- Later arguments and projections are such functions, so either can be
  -- applied before or after the composition.
  applied : {A B C : Set} (f : A → B → C) (b : B) (face : Bool)
            (wall filler : A) →
            f (compose face wall filler) b ≡
            compose face (f wall b) (f filler b)
  applied f b = mapped (λ a → f a b)

  -- The second field of a dependent pair has the type given by the first
  -- field of the same composition. Compose the pair before projecting.
  second : {A : Set} {B : A → Set} (face : Bool) (wall filler : Σ A B) →
           B (fst (compose face wall filler))
  second face wall filler = snd (compose face wall filler)

  second-on-face : {A : Set} {B : A → Set} (wall filler : Σ A B) →
                   second {B = B} true wall filler ≡ snd wall
  second-on-face wall filler = refl
