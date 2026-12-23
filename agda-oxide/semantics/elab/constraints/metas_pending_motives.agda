{-# OPTIONS --safe --without-K #-}

module metas_pending_motives where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

-- A motive applied to a stuck call says nothing about the motive elsewhere.
-- Both choices below agree while the call is stuck at the type A.
data Call : Set where
  stuck constant : Call

Motive : Set₁
Motive = Call → Set

left right : Set → Motive
left A _ = A
right A stuck = A
right A constant = ⊥

agree : ∀ A → left A stuck ≡ right A stuck
agree A = refl

-- Once the clauses are known the call reduces, and they are told apart.
transport : {A B : Set} → A ≡ B → A → B
transport refl x = x

apart : left Bool constant ≡ right Bool constant → ⊥
apart eq = transport eq true
