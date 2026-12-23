{-# OPTIONS --safe --without-K #-}

module clauses_coverage where

open import Agda.Builtin.Sigma using (Σ; _,_)

data Empty : Set where

-- A telescope of arguments that a missing case has yet to bind.
data Telescope : Set₁ where
  end : Telescope
  argument : (A : Set) → (A → Telescope) → Telescope

record Unit : Set where
  constructor unit

Arguments : Telescope → Set
Arguments end = Unit
Arguments (argument A rest) = Σ A (λ a → Arguments (rest a))

-- Some argument has an empty type, whatever the arguments before it are.
data Has-Empty : Telescope → Set₁ where
  here : ∀ {A rest} → (A → Empty) → Has-Empty (argument A rest)
  later : ∀ {A rest} → (∀ a → Has-Empty (rest a)) →
    Has-Empty (argument A rest)

-- Such a case needs no clause: no call can reach it.
unreachable : ∀ {t} → Has-Empty t → Arguments t → Empty
unreachable (here empty) (a , _) = empty a
unreachable (later rest) (a , arguments) = unreachable (rest a) arguments

-- Binding the trailing arguments before the check can only find more empty
-- types.
module Trailing (A : Set) (B : A → Set) (empty : ∀ a → B a → Empty) where
  case : Telescope
  case = argument A (λ a → argument (B a) (λ _ → end))

  found : Has-Empty case
  found = later (λ a → here (empty a))

  no-call : Arguments case → Empty
  no-call = unreachable found
