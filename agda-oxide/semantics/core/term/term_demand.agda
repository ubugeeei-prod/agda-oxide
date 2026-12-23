{-# OPTIONS --safe --without-K #-}

module term_demand where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

----------------------------------------------------------------------
-- The cells that a term reads, collected as a mask by de Bruijn index.
--
-- Going under a binder drops the first bit. Proves that a body gives the
-- same result in two environments that agree on the marked cells, so a
-- call may leave an unmarked argument unevaluated.

module Reads (V : Set) (apply : V → V → V) (abstraction : (V → V) → V)
  (extensional : ∀ {f g : V → V} → (∀ x → f x ≡ g x) →
    abstraction f ≡ abstraction g) where

  data Term : Set where
    var : ℕ → Term
    app : Term → Term → Term
    lam : Term → Term

  Env = ℕ → V

  extend : V → Env → Env
  extend x ρ zero = x
  extend x ρ (suc n) = ρ n

  eval : Env → Term → V
  eval ρ (var n) = ρ n
  eval ρ (app f x) = apply (eval ρ f) (eval ρ x)
  eval ρ (lam t) = abstraction (λ x → eval (extend x ρ) t)

  Mask = ℕ → Bool

  _==_ : ℕ → ℕ → Bool
  zero == zero = true
  zero == suc _ = false
  suc _ == zero = false
  suc m == suc n = m == n

  same : ∀ n → (n == n) ≡ true
  same zero = refl
  same (suc n) = same n

  _∨_ : Bool → Bool → Bool
  true ∨ _ = true
  false ∨ b = b

  reads : Term → Mask
  reads (var n) i = n == i
  reads (app f x) i = reads f i ∨ reads x i
  reads (lam t) i = reads t (suc i)

  Agree : Mask → Env → Env → Set
  Agree mask ρ σ = ∀ i → mask i ≡ true → ρ i ≡ σ i

  left : ∀ {a b} → a ≡ true → (a ∨ b) ≡ true
  left refl = refl

  right : ∀ a {b} → b ≡ true → (a ∨ b) ≡ true
  right true _ = refl
  right false read = read

  under : ∀ t x {ρ σ} → Agree (reads (lam t)) ρ σ →
    Agree (reads t) (extend x ρ) (extend x σ)
  under t x agree zero _ = refl
  under t x agree (suc i) read = agree i read

  unread : ∀ t {ρ σ} → Agree (reads t) ρ σ → eval ρ t ≡ eval σ t
  unread (var n) agree = agree n (same n)
  unread (app f x) {ρ} {σ} agree
    rewrite unread f {ρ} {σ} (λ i read → agree i (left read))
          | unread x {ρ} {σ} (λ i read → agree i (right (reads f i) read)) = refl
  unread (lam t) agree = extensional (λ x → unread t (under t x agree))
