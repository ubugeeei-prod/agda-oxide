{-# OPTIONS --safe --without-K #-}

module expression_lambdas where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- The names of a group such as λ (x y : A) share one written annotation,
-- which is checked for the first name only. Every name still gets the domain
-- that checking its own annotation would give.
module SharedAnnotations
  (Annotation Type : Set)
  (check : Annotation → Type)
  (same : (a b : Annotation) → Maybe (a ≡ b))
  where

  record Checked : Set where
    constructor checked
    field
      annotation : Annotation
      domain : Type
      valid : domain ≡ check annotation

  record Result (annotation : Annotation) : Set where
    constructor result
    field
      domain : Type
      valid : domain ≡ check annotation

  open Result using (domain; valid)

  reuse : Maybe Checked → (annotation : Annotation) → Result annotation
  reuse nothing a = result (check a) refl
  reuse (just (checked b type correct)) a with same b a
  ... | just refl = result type correct
  ... | nothing = result (check a) refl

  domains : Maybe Checked → List Annotation → List Type
  domains shared [] = []
  domains shared (a ∷ rest) =
    domain found ∷ domains (just (checked a (domain found) (valid found))) rest
    where found = reuse shared a

  separate : List Annotation → List Type
  separate [] = []
  separate (a ∷ rest) = check a ∷ separate rest

  cons : {x y : Type} {xs ys : List Type} → x ≡ y → xs ≡ ys →
         (x ∷ xs) ≡ (y ∷ ys)
  cons refl refl = refl

  same-domains : ∀ shared names → domains shared names ≡ separate names
  same-domains shared [] = refl
  same-domains shared (a ∷ rest) =
    cons (valid (reuse shared a)) (same-domains _ rest)
