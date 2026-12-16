{-# OPTIONS --safe --without-K #-}

module path_sources where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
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

-- A solved projection of the form λ … → v(suc i) reads slot i
-- of the outer environment. Under a fixed callee, a simple body
-- can be interpreted from its read positions and the three remaining
-- arguments. The evaluator must establish this factorization.
module Forwarded (Value Result : Set)
                 (fallback : Value)
                 (call : List Value → Value → Value → Value → Result) where
  read : List Value → Nat → Value
  read [] _ = fallback
  read (x ∷ _) zero = x
  read (_ ∷ xs) (suc i) = read xs i

  gather : List Value → List Nat → List Value
  gather xs [] = []
  gather xs (i ∷ is) = read xs i ∷ gather xs is

  -- The mask may select more inputs than the body needs. Its
  -- positions cover repeated reads in any order.
  data Covers (live : Nat → Set) : List Nat → Set where
    empty : Covers live []
    used : ∀ {i is} → live i → Covers live is → Covers live (i ∷ is)

  agree : ∀ {live xs ys} →
    (∀ i → live i → read xs i ≡ read ys i) →
    ∀ {is} → Covers live is → gather xs is ≡ gather ys is
  agree eq empty = refl
  agree {xs = xs} {ys} eq (used {i} here rest)
    rewrite eq i here | agree {xs = xs} {ys} eq rest = refl

  run : List Nat → Nat → Nat → Nat → Value → List Value → Result
  run body a b c fresh outer =
    call (gather outer body)
         (read (fresh ∷ outer) (suc a))
         (read (fresh ∷ outer) (suc b))
         (read (fresh ∷ outer) (suc c))

  reuse : ∀ {live xs ys body a b c} →
    (∀ i → live i → read xs i ≡ read ys i) →
    Covers live body → live a → live b → live c →
    ∀ fresh fresh′ → run body a b c fresh xs ≡ run body a b c fresh′ ys
  reuse {xs = xs} {ys} {a = a} {b} {c} eq covered left right last fresh fresh′
    rewrite agree {xs = xs} {ys} eq covered | eq a left | eq b right | eq c last = refl
