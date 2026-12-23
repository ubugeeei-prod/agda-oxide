{-# OPTIONS --safe --without-K #-}

module index_nested_fields where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A projected binary operation is definitionally equal to its eta
-- expansion. Matching the path determines only that operation.
module ProjectedOperation where
  record Pair : Set where
    constructor pair
    field op : ℕ → ℕ → ℕ
          tag : ℕ

  record Bundle : Set where
    constructor pack
    field inner : Pair

  open Pair using (op; tag)
  open Bundle using (inner)

  refine : (b : Bundle) (p : Pair) →
           (λ x y → op p x y) ≡ (λ x y → op (inner b) x y) →
           p ≡ pair (op (inner b)) (tag p)
  refine b p refl = refl

-- Pulling a relation back along F determines the hom field. The tag
-- remains an independent parameter of the implicit argument in observe.
module ReindexedRelation where
  record Relation (A : Set) : Set₁ where
    constructor rel
    field
      hom : A → A → Set
      tag : ℕ

  record Space : Set₁ where
    constructor space
    field
      carrier : Set
      structure : Relation carrier

  open Relation using (hom; tag)
  open Space using (carrier; structure)

  witness : (n : ℕ) → n ≡ n
  witness n = refl

  module _ (X Y : Space) (F : carrier X → carrier Y) where
    pull : carrier X → carrier X → Set
    pull = λ x y → hom (structure Y) (F x) (F y)

    recover : (hom (structure X) ≡ pull) →
      X ≡ space (carrier X) (rel pull (tag (structure X)))
    recover refl = refl

    observe : (hom (structure X) ≡ pull) → tag (structure X) ≡ tag (structure X)
    observe refl = witness _

  computes : (A : Set) (R : A → A → Set) (n : ℕ) →
    let X = space A (rel R n)
    in observe X X (λ x → x) refl ≡ refl
  computes A R n = refl
