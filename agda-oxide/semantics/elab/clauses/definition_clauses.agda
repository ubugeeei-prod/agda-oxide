{-# OPTIONS --safe --without-K #-}

module definition_clauses where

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
