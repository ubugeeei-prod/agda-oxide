{-# OPTIONS --safe --without-K #-}

module rename_inverse where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- The new value of the nested first field is copied from the earlier
-- field. Inversion reads the earlier field and the nested remainder.
module _ {a b} {A : Set a} {B : A → Set b} where
  refine : (x : A) → B x → Σ A (λ _ → Σ A B)
  refine x remainder = x , (x , remainder)

  earlier : ∀ x (remainder : B x) → fst (refine x remainder) ≡ x
  earlier x remainder = refl

  copied : ∀ x (remainder : B x) → fst (snd (refine x remainder)) ≡ x
  copied x remainder = refl

  suffix : ∀ x (remainder : B x) → snd (snd (refine x remainder)) ≡ remainder
  suffix x remainder = refl

-- The motive is inferred solely at the reconstructed pair. Reading a
-- field of q is independent of both occurrences of p in the inverse.
module Independent (p q : Σ Set (λ A → A))
                   (J : (P : Σ Set (λ A → A) → Set)
                      → P (fst p , snd p) → (a : Σ Set (λ A → A)) → P a)
                   (F : Set → Set) (k : F (fst q)) where
  example : _
  example = J (λ _ → F _) k

  result : (a : Σ Set (λ A → A)) → F (fst q)
  result = example
