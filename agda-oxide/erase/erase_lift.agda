{-# OPTIONS --safe --without-K #-}

module erase_lift where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

-- A body over locals by name, as the lowered expressions are.
data Expr : Set where
  local : Nat → Expr
  add : Expr → Expr → Expr

eval : (Nat → Nat) → Expr → Nat
eval env (local i) = env i
eval env (add a b) = eval env a + eval env b

data Free (i : Nat) : Expr → Set where
  here : Free i (local i)
  left : ∀ {a b} → Free i a → Free i (add a b)
  right : ∀ {a b} → Free i b → Free i (add a b)

cong₂ : ∀ {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
cong₂ refl refl = refl

-- A lifted definition keeps the free locals of a lambda's body as its
-- parameters. Whatever the other locals hold, the body's value is the same.
captured : ∀ e {env env′ : Nat → Nat} →
  (∀ i → Free i e → env i ≡ env′ i) → eval env e ≡ eval env′ e
captured (local i) same = same i here
captured (add a b) same =
  cong₂ (captured a (λ i free → same i (left free)))
        (captured b (λ i free → same i (right free)))
