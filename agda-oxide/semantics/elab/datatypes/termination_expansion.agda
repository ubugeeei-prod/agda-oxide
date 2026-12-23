{-# OPTIONS --safe --without-K #-}

module termination_expansion where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

data Term : Set where
  var def meta : ℕ → Term
  _·_ : Term → Term → Term

-- Replace each metavariable by the term that solved it.
instantiate : (ℕ → Term) → Term → Term
instantiate solution (var x) = var x
instantiate solution (def f) = def f
instantiate solution (meta m) = solution m
instantiate solution (t · u) = instantiate solution t · instantiate solution u

data Calls (f : ℕ) : Term → Set where
  here : Calls f (def f)
  left : ∀ {t u} → Calls f t → Calls f (t · u)
  right : ∀ {t u} → Calls f u → Calls f (t · u)

-- A written call is still there after the solutions are read.
keeps-calls : ∀ {f} solution {t} → Calls f t → Calls f (instantiate solution t)
keeps-calls solution here = here
keeps-calls solution (left c) = left (keeps-calls solution c)
keeps-calls solution (right c) = right (keeps-calls solution c)

-- Without metavariables the solutions change nothing, so the calls of the
-- term as written are all of them.
data Meta-Free : Term → Set where
  var : ∀ x → Meta-Free (var x)
  def : ∀ f → Meta-Free (def f)
  _·_ : ∀ {t u} → Meta-Free t → Meta-Free u → Meta-Free (t · u)

unchanged : ∀ solution {t} → Meta-Free t → instantiate solution t ≡ t
unchanged solution (var x) = refl
unchanged solution (def f) = refl
unchanged solution (t · u)
  rewrite unchanged solution t | unchanged solution u = refl
