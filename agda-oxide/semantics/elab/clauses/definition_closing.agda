{-# OPTIONS --safe --without-K #-}

module definition_closing where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- Definitions of a mutual group are checked together, once all of them have
-- their clauses. Each call here decreases only through the other function.
data Bool : Set where
  true false : Bool

mutual
  even : ℕ → Bool
  even zero = true
  even (suc n) = odd n

  odd : ℕ → Bool
  odd zero = false
  odd (suc n) = even n

not : Bool → Bool
not true = false
not false = true

mutual
  even-odd : ∀ n → odd n ≡ not (even n)
  even-odd zero = refl
  even-odd (suc n) = odd-even n

  odd-even : ∀ n → even n ≡ not (odd n)
  odd-even zero = refl
  odd-even (suc n) = even-odd n

-- A group agrees on a mark when every definition agrees with the first one.
trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

any-two : ∀ {first x y : Bool} → x ≡ first → y ≡ first → x ≡ y
any-two p q = trans p (sym q)
