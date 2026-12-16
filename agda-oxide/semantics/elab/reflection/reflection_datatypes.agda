{-# OPTIONS --safe --without-K #-}

module reflection_datatypes where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

-- [declareData D n A] takes the first n arguments of A as parameters.
-- A type is modelled by its spine: arguments ending in a sort.
data Spine : Set where
  sort : Spine
  argument : Spine → Spine

data Shaved : Set where
  too-many : Shaved
  indices : Spine → Shaved

shave : Nat → Spine → Shaved
shave zero type = indices type
shave (suc n) sort = too-many
shave (suc n) (argument rest) = shave n rest

arity : Spine → Nat
arity sort = zero
arity (argument rest) = suc (arity rest)

_≤_ : Nat → Nat → Bool
zero ≤ _ = true
suc m ≤ zero = false
suc m ≤ suc n = m ≤ n

data ⊥ : Set where

-- Shaving fails exactly when more parameters are asked for than the
-- type has arguments, as Agda's [TooManyParameters] does.
fits : ∀ n type → n ≤ arity type ≡ true → shave n type ≡ too-many → ⊥
fits zero type _ ()
fits (suc n) sort () _
fits (suc n) (argument rest) bound failed = fits n rest bound failed

refuses : ∀ n type → n ≤ arity type ≡ false → shave n type ≡ too-many
refuses zero type ()
refuses (suc n) sort _ = refl
refuses (suc n) (argument rest) bound = refuses n rest bound

all-parameters : ∀ type → shave (arity type) type ≡ indices sort
all-parameters sort = refl
all-parameters (argument rest) = all-parameters rest

-- The datatype goes from reserved to declared to defined. Each operation
-- applies in one stage only, and the declaration succeeds only when it
-- leaves the datatype defined.
data Stage : Set where
  reserved declared defined : Stage

data Operation : Set where
  declare-data define-data : Operation

data Outcome : Set where
  next : Stage → Outcome
  multiple-definitions missing-declaration : Outcome

step-by : Operation → Stage → Outcome
step-by declare-data reserved = next declared
step-by declare-data _ = multiple-definitions
step-by define-data reserved = missing-declaration
step-by define-data declared = next defined
step-by define-data defined = multiple-definitions

finished : Stage → Bool
finished defined = true
finished _ = false

declare-then-define :
  step-by declare-data reserved ≡ next declared →
  step-by define-data declared ≡ next defined
declare-then-define _ = refl

once : ∀ operation → step-by operation defined ≡ multiple-definitions
once declare-data = refl
once define-data = refl

declared-only-is-unfinished : finished declared ≡ false
declared-only-is-unfinished = refl
