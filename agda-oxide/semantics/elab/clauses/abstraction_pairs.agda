{-# OPTIONS --safe --without-K #-}

module abstraction_pairs where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level; _⊔_)

record Σ {a b : Level} (A : Set a) (B : A → Set b) : Set (a ⊔ b) where
  constructor _,_
  field
    fst : A
    snd : B fst
open Σ using (fst; snd)

-- A carrier with a point, and a function on the carrier.
Pointed : Set₁
Pointed = Σ Set (λ A → A)

Tagged : Set → Set₁
Tagged B = Σ Pointed (λ base → fst base → B)

-- Once the carrier is matched, the two surviving fields rebuild the pair.
rebuild : {B : Set} (A : Set) → A → (A → B) → Tagged B
rebuild A point tag = (A , point) , tag

rebuild-self : {B : Set} (p : Tagged B) →
  rebuild (fst (fst p)) (snd (fst p)) (snd p) ≡ p
rebuild-self p = refl

-- A function abstracted over the fields serves the whole pair.
abstracted : {B : Set} {C : Tagged B → Set} →
  ((A : Set) (point : A) (tag : A → B) → C (rebuild A point tag)) →
  (p : Tagged B) → C p
abstracted f p = f (fst (fst p)) (snd (fst p)) (snd p)

abstracted-tag : {B : Set} (A : Set) (point : A) (tag : A → B) →
  abstracted {C = λ _ → B} (λ _ x t → t x) (rebuild A point tag) ≡ tag point
abstracted-tag A point tag = refl
