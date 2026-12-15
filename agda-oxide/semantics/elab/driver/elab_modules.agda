{-# OPTIONS --safe --without-K #-}

module elab_modules where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import elab_session public using
  (Status; unseen; checking; checked; Action; start; cycle; reuse; request
  ; after; cycle-refused; reuse-stable; start-only-unseen)

-- The table of modules, keyed by name.
Table : Set
Table = ℕ → Status

_[_↦_] : Table → ℕ → Status → Table
(τ [ k ↦ s ]) n with n == k
... | true = s
... | false = τ n

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

-- Marking a module records its status …
marked : ∀ τ k s → (τ [ k ↦ s ]) k ≡ s
marked τ k s rewrite ==-refl k = refl

-- … and leaves every other module as it was: checking an import never
-- forgets or invents the result of another module.
others : ∀ τ k s n → (n == k) ≡ false → (τ [ k ↦ s ]) n ≡ τ n
others τ k s n n≢k rewrite n≢k = refl
