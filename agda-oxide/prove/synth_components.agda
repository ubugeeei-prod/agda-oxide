{-# OPTIONS --safe --without-K #-}
module synth_components where

-- A model of the projection components in synth_components.ml. A record
-- type has fields; a field's type may be a record again. `paths` lists the
-- projections of a value, the fields of those fields, and so on, at most
-- `depth` deep, as `projections` does; each path costs a local plus one
-- projection per step.
--
-- The proofs show that every path is nonempty and no longer than the
-- depth, and that each projection adds Mimer's projection cost, so the
-- search's cost bound bounds the projections it applies. They do not cover the record types themselves,
-- unification, or the goal's key.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

-- A type: either not a record, or a record with the types of its fields.
data Type : Set where
  other  : Type
  record′ : List Type → Type

infixr 5 _++_
_++_ : ∀ {A : Set} → List A → List A → List A
[] ++ right = right
(x ∷ left) ++ right = x ∷ (left ++ right)

map : ∀ {A B : Set} → (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs

length : ∀ {A : Set} → List A → Nat
length [] = zero
length (x ∷ xs) = suc (length xs)

-- A path is the list of field positions it projects.
Path : Set
Path = List Nat

paths : Nat → Type → List Path
fields : Nat → Nat → List Type → List Path

paths zero type = []
paths (suc depth) other = []
paths (suc depth) (record′ types) = fields depth zero types

fields depth position [] = []
fields depth position (type ∷ types) =
  ((position ∷ []) ∷ map (position ∷_) (paths depth type))
  ++ fields depth (suc position) types

cost-local cost-projection : Nat
cost-local = 3
cost-projection = 3

-- `cost_local + cost_projection * List.length path`, one step at a time.
cost : Path → Nat
cost [] = cost-local
cost (position ∷ path) = cost-projection + cost path

------------------------------------------------------------------------
-- Every path is nonempty and at most `depth` long

data All {A : Set} (P : A → Set) : List A → Set where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

all-++ : ∀ {A : Set} {P : A → Set} {xs ys} → All P xs → All P ys → All P (xs ++ ys)
all-++ [] right = right
all-++ (p ∷ left) right = p ∷ all-++ left right

all-map : ∀ {A B : Set} {P : A → Set} {Q : B → Set} (f : A → B) →
          (∀ {x} → P x → Q (f x)) → ∀ {xs} → All P xs → All Q (map f xs)
all-map f lift [] = []
all-map f lift (p ∷ ps) = lift p ∷ all-map f lift ps

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

data Bounded (depth : Nat) (path : Path) : Set where
  bounded : ∀ {first rest} → path ≡ (first ∷ rest) → length path ≤ depth →
            Bounded depth path

within : ∀ depth type → All (Bounded depth) (paths depth type)
within-fields : ∀ depth position types →
                All (Bounded (suc depth)) (fields depth position types)

within zero type = []
within (suc depth) other = []
within (suc depth) (record′ types) = within-fields depth zero types

within-fields depth position [] = []
within-fields depth position (type ∷ types) =
  bounded refl (s≤s z≤n)
  ∷ all-++ (all-map (position ∷_) extend (within depth type))
      (within-fields depth (suc position) types)
  where
    extend : ∀ {path} → Bounded depth path → Bounded (suc depth) (position ∷ path)
    extend (bounded refl below) = bounded refl (s≤s below)

------------------------------------------------------------------------
-- Each projection costs as much as Mimer's costProj

cost-step : ∀ position path → cost (position ∷ path) ≡ 3 + cost path
cost-step position path = refl

cost-one : ∀ position → cost (position ∷ []) ≡ 6
cost-one position = refl
