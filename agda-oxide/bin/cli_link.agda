{-# OPTIONS --safe --without-K #-}

module cli_link where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The wrapper declares exactly one entry symbol. A closed entry takes no
-- input; an entry over naturals takes one input, and also an arena when
-- it allocates.
data Result : Set where
  bool-result nat-result nat-function bool-function : Result

data Symbol : Set where
  closed unary with-arena : Symbol

symbol : Result → Nat → Symbol
symbol bool-result _ = closed
symbol nat-result _ = closed
symbol nat-function zero = unary
symbol nat-function (suc _) = with-arena
symbol bool-function zero = unary
symbol bool-function (suc _) = with-arena

data Function : Result → Set where
  nat : Function nat-function
  bool : Function bool-function

-- An arena is only ever handed to an entry over naturals.
arena-function : ∀ result arena → symbol result arena ≡ with-arena →
  Function result
arena-function bool-result _ ()
arena-function nat-result _ ()
arena-function nat-function zero ()
arena-function nat-function (suc _) refl = nat
arena-function bool-function zero ()
arena-function bool-function (suc _) refl = bool

-- A closed entry ignores the arena size.
closed-ignores-arena : ∀ arena → symbol bool-result arena ≡ closed
closed-ignores-arena _ = refl
