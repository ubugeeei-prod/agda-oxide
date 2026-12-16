{-# OPTIONS --safe --without-K #-}

module path_sources where

open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A fixed interpretation of two projections and three applications.
-- The read positions may change independently across environments.
module Projected (Env Value Point Result : Set)
                 (read : Env → Nat → Value)
                 (project : Value → Nat → Nat → Value)
                 (apply : Value → Value → Value)
                 (resume : Value → Point → Result)
                 (f p g q : Nat) where
  record Layout : Set where
    constructor slots
    field
      receiver left right argument : Nat

  source : Env → Layout → Value
  source env (slots r x y z) =
    apply (project (apply (apply (project (read env r) f p)
                                 (read env x)) (read env y)) g q)
          (read env z)

  -- The cached source is independent of the point. The residual
  -- continuation receives the current point on both sides of the law.
  reuse : ∀ env env′ r x y z r′ x′ y′ z′ →
    read env r ≡ read env′ r′ →
    read env x ≡ read env′ x′ →
    read env y ≡ read env′ y′ →
    read env z ≡ read env′ z′ →
    ∀ current → resume (source env (slots r x y z)) current ≡
                 resume (source env′ (slots r′ x′ y′ z′)) current
  reuse env env′ r x y z r′ x′ y′ z′ er ex ey ez current
    rewrite er | ex | ey | ez = refl
