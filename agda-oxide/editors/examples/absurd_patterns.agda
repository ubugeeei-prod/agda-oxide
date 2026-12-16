-- Absurd patterns: cases that cannot happen.
--
-- When a variable's type has no constructors that fit, a case split
-- writes the absurd pattern `()` and the clause needs no right-hand side.
-- The empty type `⊥` has no constructors at all; an equation between
-- different constructors, such as `zero ≡ suc n`, has no proof.

module absurd_patterns where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

data Fin : Nat → Set where
  fzero : {n : Nat} → Fin (suc n)
  fsuc  : {n : Nat} → Fin n → Fin (suc n)

-- 1. From a proof of `⊥` anything follows. Split on `bottom`: there is no
--    case left, so the clause becomes `elim ()`.
elim : {A : Set} → ⊥ → A
elim bottom = {! bottom !}

-- 2. `Fin zero` is empty: neither constructor's index is `zero`.
noFin : Fin zero → ⊥
noFin i = {! i !}

-- 3. Zero is not a successor. Splitting on the proof finds no case.
zeroNotSuc : {n : Nat} → zero ≡ suc n → ⊥
zeroNotSuc p = {! p !}

-- 4. Negation is a function into `⊥`. Refine introduces the proof as a
--    variable `x`; then give `zeroNotSuc x`.
zeroIsNotOne : 0 ≡ 1 → ⊥
zeroIsNotOne = ?

-- 5. Splitting `i : Fin n` refines `n` too: in each clause the hidden
--    length is a successor, so `fzero` and `fsuc i` both fit.
toNat : {n : Nat} → Fin n → Nat
toNat i = {! i !}
