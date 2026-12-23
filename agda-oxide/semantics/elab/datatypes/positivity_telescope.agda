{-# OPTIONS --safe --without-K #-}

module positivity_telescope where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- A constructor type is a telescope over a target.
data Type : Set where
  target : ℕ → Type
  pi : ℕ → Type → Type

telescope : List ℕ → ℕ → Type
telescope [] result = target result
telescope (domain ∷ domains) result = pi domain (telescope domains result)

length : List ℕ → ℕ
length [] = 0
length (_ ∷ domains) = suc (length domains)

_++_ : List ℕ → List ℕ → List ℕ
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

drop-parameters : ℕ → Type → Type
drop-parameters zero type = type
drop-parameters (suc count) (pi _ body) = drop-parameters count body
drop-parameters (suc count) (target result) = target result

split-fields : ℕ → Type → Σ (List ℕ) (λ _ → Type)
split-fields zero type = [] , type
split-fields (suc count) (target result) = [] , target result
split-fields (suc count) (pi domain body) =
  let fields , rest = split-fields count body in domain ∷ fields , rest

-- Dropping the parameters leaves the telescope of the fields.
drops-parameters : ∀ parameters fields result →
  drop-parameters (length parameters) (telescope (parameters ++ fields) result)
    ≡ telescope fields result
drops-parameters [] fields result = refl
drops-parameters (_ ∷ parameters) fields result =
  drops-parameters parameters fields result

-- Splitting it returns exactly the fields, in order, and the target.
splits-fields : ∀ fields result →
  split-fields (length fields) (telescope fields result)
    ≡ (fields , target result)
splits-fields [] result = refl
splits-fields (_ ∷ fields) result rewrite splits-fields fields result = refl
