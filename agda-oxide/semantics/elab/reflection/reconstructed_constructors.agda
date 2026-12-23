{-# OPTIONS --safe --without-K #-}

module reconstructed_constructors where

open import Agda.Primitive using (lzero)
open import Agda.Builtin.Bool using (true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Reflection
  using (Term; TC; bindTC; inferType; withReconstructed; checkType; unify;
         typeError; strErr; con; def; lam; meta; var; abs; arg; unknown;
         visible; hidden; Visibility; Arg; arg-info; modality; relevant;
         quantity-ω)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤)

-- The parameters of a checked pair come back as the goal wrote them, with
-- the addition unreduced, and each field is a hole.
blank : Visibility → Arg Term
blank v = arg (arg-info v (modality relevant quantity-ω)) unknown

pair : Term
pair = con (quote _,_)
           (blank hidden ∷ blank hidden ∷ blank hidden ∷ blank hidden ∷
            blank visible ∷ blank visible ∷ [])

macro
  make : Term → TC ⊤
  make h = bindTC (inferType h) λ ty →
    bindTC (withReconstructed true (checkType pair ty)) λ where
      t@(con (quote _,_)
         (arg (arg-info hidden _) (def (quote lzero) []) ∷
          arg (arg-info hidden _) (def (quote lzero) []) ∷
          arg (arg-info hidden _) (def (quote _≡_) _) ∷
          arg (arg-info hidden _) (lam visible (abs _
            (def (quote _≡_) (_ ∷ _ ∷ arg _ (def (quote _+_) _) ∷ _)))) ∷
          arg _ m@(meta _ (arg (arg-info hidden _) (var 0 []) ∷ [])) ∷
          arg _ n@(meta _ (arg (arg-info hidden _) (var 0 []) ∷ [])) ∷ [])) →
        bindTC (unify h t) λ _ →
        bindTC (unify m (con (quote refl) [])) λ _ →
        unify n (con (quote refl) [])
      _ → typeError (strErr "wrong reconstructed pair" ∷ [])

example : {i : Nat} → Σ (3 ≡ 3) (λ _ → 1 + 1 ≡ 2)
example {i} = make

proof : example {0} ≡ (refl , refl)
proof = refl
