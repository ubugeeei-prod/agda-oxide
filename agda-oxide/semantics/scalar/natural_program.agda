{-# OPTIONS --safe --without-K #-}

module natural_program where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

-- A case tree numbers its splits from the oldest binding, while the
-- environment lists values from the newest. With [slot] bindings before a
-- value and [variable] after it, reading the environment at [variable] finds
-- that value, so slot s among n bindings is variable n - 1 - s.
variable-at : {A : Set} → Nat → List A → Maybe A
variable-at _ [] = nothing
variable-at zero (x ∷ _) = just x
variable-at (suc n) (_ ∷ xs) = variable-at n xs

length : {A : Set} → List A → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)

-- Bind each of the later values, oldest first.
bind-all : {A : Set} → List A → List A → List A
bind-all [] env = env
bind-all (x ∷ later) env = bind-all later (x ∷ env)

suc-right : ∀ m n → suc (m + n) ≡ m + suc n
suc-right zero n = refl
suc-right (suc m) n rewrite suc-right m n = refl

deeper : {A : Set} (later env : List A) (n : Nat) →
         variable-at (length later + n) (bind-all later env) ≡ variable-at n env
deeper [] env n = refl
deeper (x ∷ later) env n
  rewrite suc-right (length later) n = deeper later (x ∷ env) (suc n)

zero-right : ∀ n → n + zero ≡ n
zero-right zero = refl
zero-right (suc n) rewrite zero-right n = refl

slot-variable : {A : Set} (older later : List A) (x : A) →
                variable-at (length later) (bind-all later (x ∷ older)) ≡ just x
slot-variable older later x with deeper later (x ∷ older) zero
... | found rewrite zero-right (length later) = found
