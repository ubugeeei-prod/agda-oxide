{-# OPTIONS --safe --without-K #-}

module unify_result_heads where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤; tt)

-- The body of a clause over one argument. It returns a value starting with a
-- constant, the argument itself, the image of an alias that forwards another
-- body, or a result computed in some other way.
data Body : Set where
  constant : Nat → Body
  argument : Body
  alias    : Body → Body
  computed : (Nat → Nat) → Body

data Head : Set where
  known   : Nat → Head
  given   : Head
  unknown : Head

-- Values are represented by the constant they start with.
result : Body → Nat → Nat
result (constant c) x = c
result argument     x = x
result (alias b)    x = result b x
result (computed f) x = f x

head : Body → Head
head (constant c) = known c
head argument     = given
head (alias b)    = head b
head (computed f) = unknown

-- What a head says about the results of its clause. An unknown head says
-- nothing, so it cannot rule the clause out.
Describes : Head → (Nat → Nat) → Set
Describes (known c) f = (x : Nat) → f x ≡ c
Describes given     f = (x : Nat) → f x ≡ x
Describes unknown   f = ⊤

sound : (b : Body) → Describes (head b) (result b)
sound (constant c) = λ x → refl
sound argument     = λ x → refl
sound (alias b)    = sound b
sound (computed f) = tt

-- Matching gives the argument a constructor, and with it a body that
-- returned the argument.
fill : Nat → Body → Body
fill c (constant d) = constant d
fill c argument     = constant c
fill c (alias b)    = alias (fill c b)
fill c (computed f) = computed f

filled : (c : Nat) (b : Body) → result (fill c b) c ≡ result b c
filled c (constant d) = refl
filled c argument     = refl
filled c (alias b)    = filled c b
filled c (computed f) = refl
