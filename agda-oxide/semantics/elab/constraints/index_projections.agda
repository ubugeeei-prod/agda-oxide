{-# OPTIONS --safe --without-K #-}

module index_projections where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- An equation on the first projection of an eta record determines that
-- field. The second field stays open, at the type of the new first field.
module FirstField {A : Set} {B : A → Set} where

  refine : (p : Σ A B) (a : A) → fst p ≡ a → Σ (B a) λ b → p ≡ (a , b)
  refine p _ refl = snd p , refl

  refined-solves : (p : Σ A B) (a : A) (b : B a) → p ≡ (a , b) → fst p ≡ a
  refined-solves _ _ _ refl = refl

-- `from_point` solves `point (base n) = v`. It rebuilds the inner pair with
-- the original carrier, and leaves the outer second field open.
module NestedPoint {P : Σ Set (λ X → X) → Set} where

  refine : (n : Σ (Σ Set λ X → X) P) (v : fst (fst n)) → snd (fst n) ≡ v →
    Σ (P (fst (fst n) , v)) λ rest → n ≡ ((fst (fst n) , v) , rest)
  refine n _ refl = snd n , refl
