{-# OPTIONS --safe --without-K #-}

module index_paths where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- An earlier function interval and a later constructor coordinate can
-- belong to distinct exposed arguments. Both endpoint obligations remain
-- when the second argument is refined.
module ExposedFaces where
  data Witness {A : Set} (owns : A → Bool) : List A → Set where
    here : ∀ {x xs} → owns x ≡ true → Witness owns (x ∷ xs)
    later : ∀ {x xs} → Witness owns xs → Witness owns (x ∷ xs)

  exposes : {A : Set} → (A → Bool) → List A → Bool
  exposes f [] = false
  exposes f (x ∷ xs) with f x
  ... | true = true
  ... | false = exposes f xs

  sound : ∀ {A} (f : A → Bool) xs → exposes f xs ≡ true → Witness f xs
  sound f [] ()
  sound f (x ∷ xs) eq with f x in test
  ... | true = here test
  ... | false = later (sound f xs eq)

  separate : ∀ {A} (f g : A → Bool) xs →
             exposes f xs ≡ true → exposes g xs ≡ true →
             Σ (Witness f xs) (λ _ → Witness g xs)
  separate f g xs p q = sound f xs p , sound g xs q

  triple : ∀ {A} (f g h : A → Bool) xs →
           exposes f xs ≡ true → exposes g xs ≡ true → exposes h xs ≡ true →
           Σ (Witness f xs) (λ _ → Σ (Witness g xs) (λ _ → Witness h xs))
  triple f g h xs p q r = sound f xs p , separate g h xs q r
