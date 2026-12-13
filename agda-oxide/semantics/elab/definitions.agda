{-# OPTIONS --safe --without-K #-}

module definitions where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

module LaterClause where
  open import Agda.Builtin.Maybe using (Maybe; just)
  open import Agda.Builtin.Sigma using (_,_)

  case_of_ : {A B : Set} → A → (A → B) → B
  case x of f = f x

  extract : ℕ → Maybe ℕ
  extract zero = just 0
  extract (suc n) = just n

  detect : ℕ → ℕ → ℕ
  detect (suc _) o = 2
  detect z o = case (extract z , extract o) of λ where
    (just 0 , just 1) → 1
    _ → 0

  first : ∀ n m → detect (suc n) m ≡ 2
  first n m = refl

  second : detect 0 2 ≡ 1
  second = refl

  fallback : detect 0 0 ≡ 0
  fallback = refl

-- A definition made inside a context is published as a closed function of
-- that context: its type is prefixed by one binder per slot. Inside the
-- context it is used applied to those slots again.

infixr 5 _⇒_

data Type : Set where
  ι : Type
  _⇒_ : Type → Type → Type

arity : Type → ℕ
arity ι = 0
arity (A ⇒ B) = suc (arity B)

-- Close a type over a context, outermost slot first.
close : List Type → Type → Type
close [] T = T
close (A ∷ Γ) T = A ⇒ close Γ T

size : List Type → ℕ
size [] = 0
size (_ ∷ Γ) = suc (size Γ)

-- The published function takes exactly the context's slots before its own
-- arguments.
arity-close : ∀ Γ T → arity (close Γ T) ≡ size Γ + arity T
arity-close [] T = refl
arity-close (A ∷ Γ) T rewrite arity-close Γ T = refl

-- Apply a type to n arguments.
after : ℕ → Type → Type
after zero T = T
after (suc n) ι = ι
after (suc n) (A ⇒ B) = after n B

-- Applied to its context, the published function has the type it was given
-- inside that context: the reference and the definition agree.
after-close : ∀ Γ T → after (size Γ) (close Γ T) ≡ T
after-close [] T = refl
after-close (A ∷ Γ) T = after-close Γ T

-- A definition at top level is published unchanged.
close-empty : ∀ T → close [] T ≡ T
close-empty T = refl

-- Closing over two contexts in turn is closing over their concatenation:
-- a definition in a nested module takes the parameters of every enclosing one.
infixr 5 _++_

_++_ : List Type → List Type → List Type
[] ++ Δ = Δ
(A ∷ Γ) ++ Δ = A ∷ (Γ ++ Δ)

close-++ : ∀ Γ Δ T → close (Γ ++ Δ) T ≡ close Γ (close Δ T)
close-++ [] Δ T = refl
close-++ (A ∷ Γ) Δ T rewrite close-++ Γ Δ T = refl

-- Dependent types, generalized variables, and the refinement of slots by
-- pattern matching are not modeled here.

-- A local signature can learn its datatype parameter from the enclosing
-- clause. The helper's own constructor pattern does not determine it.
data Witness (A : Set) : Set where
  witness : A → Witness A

Claim : {A : Set} → Witness A → Set
Claim value = ℕ

use-local : Witness ℕ → ℕ
use-local value = helper value zero
  where
  helper : ∀ value (claim : Claim value) → ℕ
  helper (witness _) claim = claim

use-local-β : use-local (witness zero) ≡ zero
use-local-β = refl

use-named : Witness ℕ → ℕ
use-named value = helper value zero
  module Named where
    helper : ∀ value (claim : Claim value) → ℕ
    helper (witness _) claim = claim

use-named-β : Named.helper (witness zero) (witness zero) zero ≡ zero
use-named-β = refl

-- Each new binding is visible in the next binding's right-hand side.
-- Its own right-hand side still reads the surrounding variable.
record Pair : Set where
  constructor pair
  field first second : ℕ

from-pattern : ℕ → ℕ
from-pattern x =
  let pair x _ = pair (suc x) zero
      pair next _ = pair x zero
  in next

pattern-shadow : ∀ x → from-pattern x ≡ suc x
pattern-shadow x = refl

from-name : ℕ → ℕ
from-name x =
  let x = suc x
      next = x
  in next

name-shadow : ∀ x → from-name x ≡ suc x
name-shadow x = refl

-- A named field module closes over the argument before the projection
-- and the argument after it, in the same order as the field helper.
record Operator : Set where
  field apply : ℕ → ℕ

module Addition where
  add : ℕ → Operator
  add n .Operator.apply m = result module Field where
    result : ℕ
    result = n + m

field-application : ∀ n m → Addition.Field.result n m ≡ Operator.apply (Addition.add n) m
field-application n m = refl

-- An irrelevant local value can depend on an irrelevant field. Only
-- the visible component determines the result up to definitional equality.
record Bounded : Set where
  constructor bounded
  field
    value : ℕ
    .bound : ℕ

advance : Bounded → Bounded
advance (bounded n p) =
  let .q : ℕ
      q = suc p
  in bounded (suc n) q

advance-visible : ∀ n p → advance (bounded n p) ≡ bounded (suc n) zero
advance-visible n p = refl

-- A compiled point clause must justify every nested use of the same
-- recursor. The point rule for one layer suffices for any finite depth.
module NestedPoint {T A : Set} (node : T → T) (step : A → A)
                   (fold : T → A) (point : ∀ x → fold (node x) ≡ step (fold x)) where
  iter : ∀ {B : Set} → (B → B) → ℕ → B → B
  iter f zero x = x
  iter f (suc n) x = f (iter f n x)

  compose : ∀ {u v w} → u ≡ step v → v ≡ w → u ≡ step w
  compose refl refl = refl

  nested : ∀ n x → fold (iter node n x) ≡ iter step n (fold x)
  nested zero x = refl
  nested (suc n) x = compose (point (iter node n x)) (nested n x)

-- A typed let may change the type of an enclosing variable. Its own
-- right-hand side still refers to that variable. The next binding
-- receives the result, including when it shadows the same name again.
module SequentialLet {A B C : Set} (f : A → B) (g : B → C) where
  run : A → C
  run x =
    let x : B
        x = f x
        x : C
        x = g x
    in x

  composed : (x : A) → run x ≡ g (f x)
  composed x = refl
