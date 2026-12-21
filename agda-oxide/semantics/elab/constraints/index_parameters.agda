{-# OPTIONS --safe --without-K #-}

module index_parameters where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)

-- A parameter supplied from the preceding context can be instantiated
-- after refining the first field. The remaining field retains its family.
module First {Γ A X : Set} (B : X → Set) (build : A → X) where

  replace : (p : Γ → A) (γ : Γ) → B (build (p γ)) → Σ X B
  replace p γ b = build (p γ) , b

  first : (p : Γ → A) (γ : Γ) (b : B (build (p γ))) →
          fst (replace p γ b) ≡ build (p γ)
  first p γ b = refl

  refine : (p : Γ → A) (γ : Γ) (x : Σ X B) →
           fst x ≡ build (p γ) → B (build (p γ))
  refine p γ (_ , b) refl = b
