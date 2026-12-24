{-# OPTIONS --safe --without-K #-}

module context_cohesion where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The scopes of `--cohesion`. A flat argument may mention flat variables
-- only. `Context.argument_scope` enters such an argument by raising
-- `flat_from`, and `Context.flat_use` decides each variable. This is a
-- specification of that rule for applications. It does not refine the
-- OxCaml code.
module Cohesion where
  data Flag : Set where
    flat continuous : Flag

  Context : Set
  Context = ℕ → Flag

  data Expr : Set where
    var : ℕ → Expr
    apply : Expr → Expr → Expr
    -- the argument of a function with a flat domain
    apply-flat : Expr → Expr → Expr

  -- Whether all variables can be used, or only the flat ones.
  data Scope : Set where
    every only-flat : Scope

  data Usable : Scope → Flag → Set where
    every : ∀ {f} → Usable every f
    only-flat : Usable only-flat flat

  data Uses (Γ : Context) : Scope → Expr → Set where
    var : ∀ {s i} → Usable s (Γ i) → Uses Γ s (var i)
    apply : ∀ {s f a} → Uses Γ s f → Uses Γ s a → Uses Γ s (apply f a)
    apply-flat : ∀ {s f a} → Uses Γ s f → Uses Γ only-flat a →
      Uses Γ s (apply-flat f a)

  -- What a flat argument contains can be used anywhere.
  relax : ∀ {Γ s e} → Uses Γ only-flat e → Uses Γ s e
  relax {s = every} (var _) = var every
  relax {s = only-flat} (var u) = var u
  relax (apply f a) = apply (relax f) (relax a)
  relax (apply-flat f a) = apply-flat (relax f) a

  substitute : (ℕ → Expr) → Expr → Expr
  substitute σ (var i) = σ i
  substitute σ (apply f a) = apply (substitute σ f) (substitute σ a)
  substitute σ (apply-flat f a) = apply-flat (substitute σ f) (substitute σ a)

  -- Every variable gets a value of the scope that its flag asks for.
  Values : Context → Context → (ℕ → Expr) → Set
  Values Γ Δ σ = ∀ {s} i → Usable s (Γ i) → Uses Δ s (σ i)

  -- Substitution keeps a checked expression checked. A beta step and the
  -- solution of a metavariable are instances.
  preserved : ∀ {Γ Δ σ s e} → Values Γ Δ σ → Uses Γ s e →
    Uses Δ s (substitute σ e)
  preserved v (var {i = i} u) = v i u
  preserved v (apply f a) = apply (preserved v f) (preserved v a)
  preserved v (apply-flat f a) = apply-flat (preserved v f) (preserved v a)

  extend : Flag → Context → Context
  extend f Γ zero = f
  extend f Γ (suc i) = Γ i

  instantiate : Expr → ℕ → Expr
  instantiate a zero = a
  instantiate a (suc i) = var i

  -- The argument of a flat binder must itself be checked in a flat scope.
  beta : ∀ {Γ s a b} → Uses Γ only-flat a → Uses (extend flat Γ) s b →
    Uses Γ s (substitute (instantiate a) b)
  beta {Γ} {a = a} argument = preserved values
    where
      values : Values (extend flat Γ) Γ (instantiate a)
      values zero _ = relax argument
      values (suc i) u = var u

  data Empty : Set where

  -- Without that condition the result can put a continuous variable into a
  -- flat argument.
  escaping : Uses (λ _ → continuous) every
    (substitute (instantiate (var zero)) (apply-flat (var 1) (var zero))) → Empty
  escaping (apply-flat _ (var ()))
