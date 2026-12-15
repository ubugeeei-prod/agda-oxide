{-# OPTIONS --safe --without-K #-}

module generalized_constraints where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)

-- Abstract the membership tests after collecting postponed equations.
-- The level flag means a full-context level of a constrained carrier.
data Origin : Set where
  written inferred : Origin

data Variable : Set where
  var : Nat → Origin → Bool → Bool → Variable

retry : Variable → Bool
retry (var _ written _ _) = false
retry (var _ inferred true _) = true
retry (var _ inferred false level) = level

select : Bool → List Variable → List Variable
select b [] = []
select true (x ∷ xs) with retry x
... | true = x ∷ select true xs
... | false = select true xs
select false (x ∷ xs) with retry x
... | true = select false xs
... | false = x ∷ select false xs

-- A witness consumes one original element per step in its original
-- order. Each deferred element has inferred origin, and every rigid
-- element carries a negative decision.
data Split : List Variable → List Variable → List Variable → Set where
  done : Split [] [] []
  later : ∀ {n c l xs ys zs} →
    retry (var n inferred c l) ≡ true →
    Split xs ys zs →
    Split (var n inferred c l ∷ xs) (var n inferred c l ∷ ys) zs
  fixed : ∀ {x xs ys zs} →
    retry x ≡ false → Split xs ys zs → Split (x ∷ xs) ys (x ∷ zs)

partition : (xs : List Variable) → Split xs (select true xs) (select false xs)
partition [] = done
partition (var n written c l ∷ xs) = fixed refl (partition xs)
partition (var n inferred true l ∷ xs) = later refl (partition xs)
partition (var n inferred false true ∷ xs) = later refl (partition xs)
partition (var n inferred false false ∷ xs) = fixed refl (partition xs)
