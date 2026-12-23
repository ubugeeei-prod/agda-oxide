{-# OPTIONS --safe --without-K #-}

module size_change where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import order using (Order; ⁇; le; lt; compose; ¬_)

-- Iterating a loop at the default cutoff.

infixr 8 _^_

_^_ : Order → ℕ → Order
o ^ zero = le
o ^ suc n = compose 0 o (o ^ n)

-- A loop that strictly decreases an argument decreases it every time around.
lt-iterates : ∀ n → lt ^ suc n ≡ lt
lt-iterates zero = refl
lt-iterates (suc n) rewrite lt-iterates n = refl

-- A loop that only preserves an argument never decreases it, however often
-- it runs. This is why an idempotent loop needs a strict decrease.
le-iterates : ∀ n → le ^ n ≡ le
le-iterates zero = refl
le-iterates (suc n) rewrite le-iterates n = refl

le≢lt : ¬ (le ≡ lt)
le≢lt ()

le-never-decreases : ∀ n → ¬ (le ^ n ≡ lt)
le-never-decreases n p rewrite le-iterates n = le≢lt p

-- An unknown comparison stays unknown.
⁇-iterates : ∀ n → ⁇ ^ suc n ≡ ⁇
⁇-iterates n = refl

-- These laws are the algebra of call matrices. They do not prove the
-- size-change principle itself: that every infinite call sequence must
-- contain an infinitely decreasing thread relies on Ramsey's theorem and is
-- assumed. Nor do they prove that Agda's closure, which keeps only the least
-- informative calls, decides the same as the full one: it does not, and agx
-- follows Agda's.
