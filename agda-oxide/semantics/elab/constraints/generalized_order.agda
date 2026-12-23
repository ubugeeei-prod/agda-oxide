{-# OPTIONS --safe --without-K #-}

module generalized_order where

open import Agda.Builtin.Nat using (zero; suc; _+_; _<_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The index of T must precede k. The independent u still follows k.
module LaterIndex where
  data T (m : ℕ) : Set where
  data R (v : ℕ) {A : Set} {m : ℕ} (f : A → T m) (u : ℕ) : Set where
    done : R v f u
  variable
    u v : ℕ
    U V : Set
    k : U → V
  test : R v k u
  test {v = v} {k = k} {u = u} = done

  computes : (g : ℕ → T 3) → test {9} {ℕ} {3} {g} {11} ≡ done
  computes g = refl

-- An equation can make an earlier variable depend on a later one.
module Dependency where
  data Cell (n : ℕ) : Set where
    box : Cell n

  variable
    T : Set
    x : T
    n : ℕ

  swap : x ≡ box {n = n} → box {n = n} ≡ x
  swap refl = refl

  ordered : box {n = 0} ≡ box {n = 0}
  ordered = swap {0} {box} refl
