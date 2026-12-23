{-# OPTIONS --safe --without-K #-}

module instances_frozen_parameters where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)

-- Model the selection of identities after recognition of written
-- types and unary or binary families. Keep input levels separate.
-- Recognition and instance resolution are outside this specification.
data Written : Set where
  type-var : Nat → Nat → Written
  family : Nat → Nat → Nat → Written
  relation : Nat → Nat → Nat → Nat → Written

data Member {A : Set} (x : A) : List A → Set where
  here : ∀ {xs} → Member x (x ∷ xs)
  there : ∀ {y xs} → Member x xs → Member x (y ∷ xs)

variable-id : Written → Nat
variable-id (type-var x _) = x
variable-id (family x _ _) = x
variable-id (relation x _ _ _) = x

result-level : Written → Nat
result-level (type-var _ ℓ) = ℓ
result-level (family _ _ ℓ) = ℓ
result-level (relation _ _ _ ℓ) = ℓ

select : List Written → List Nat → List Nat
select [] acc = acc
select (w ∷ ws) acc = select ws (variable-id w ∷ result-level w ∷ acc)

data Required (id : Nat) (ws : List Written) : Set where
  written : ∀ {w} → Member w ws → Member id (variable-id w ∷ result-level w ∷ []) →
            Required id ws

-- Any selected identity comes from a written variable or its result
-- level. A domain level alone cannot justify freezing that identity.
sound-with : ∀ {id all} (ws : List Written) {acc} →
             (∀ {w} → Member w ws → Member w all) →
             (Member id acc → Required id all) →
             Member id (select ws acc) → Required id all
sound-with [] included old p = old p
sound-with {id} {all} (w ∷ ws) {acc} included old =
  sound-with ws (λ q → included (there q)) step
  where
  step : Member id (variable-id w ∷ result-level w ∷ acc) → Required id all
  step here = written (included here) here
  step (there here) = written (included here) (there here)
  step (there (there p)) = old p

sound : ∀ {id} (ws : List Written) → Member id (select ws []) → Required id ws
sound ws = sound-with ws (λ p → p) (λ ())
