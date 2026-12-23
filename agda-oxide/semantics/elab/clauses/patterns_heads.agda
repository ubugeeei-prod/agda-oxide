{-# OPTIONS --safe --without-K #-}

module patterns_heads where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

-- A clause head written with an operator defines the
-- operator whose clauses are awaited.
module AwaitedOperator where
  infixl 6 _⊕_
  _⊕_ : ℕ → ℕ → ℕ
  zero ⊕ b = b
  suc a ⊕ b = suc (a ⊕ b)

  agrees : ∀ a b → a ⊕ b ≡ a + b
  agrees zero b = refl
  agrees (suc a) b rewrite agrees a b = refl

-- A part of an ordinary mixfix operator binds a variable in the arguments of
-- an awaited function when the operator's opening is absent.
module BoundPart where
  data Reveal_is_ (x : ℕ) : ℕ → Set where
    seen : Reveal x is x

  value : ∀ {x y} → Reveal x is y → ℕ
  value {x} seen = x

  double : ℕ → ℕ
  double is = is + is

  double-β : ∀ n → double n ≡ n + n
  double-β n = refl

-- A constructor bracket inside an argument is a pattern of the same head.
module BracketArgument where
  data Box : Set where
    [_] : ℕ → Box

  open-box : Box → List ℕ → ℕ
  open-box [ n ] [] = n
  open-box [ n ] (m ∷ _) = n + m

  opened : ∀ n → open-box [ n ] [] ≡ n
  opened n = refl
