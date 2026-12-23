{-# OPTIONS --safe --without-K #-}

module verbosity where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- Keys and levels as numbers.
Levels : Set
Levels = List (Σ Nat λ _ → Nat)

if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

lookup : Nat → Levels → Maybe Nat
lookup key [] = nothing
lookup key ((other , level) ∷ rest) =
  if key == other then just level else lookup key rest

remove : Nat → Levels → Levels
remove key [] = []
remove key ((other , level) ∷ rest) =
  if key == other then remove key rest else ((other , level) ∷ remove key rest)

set : Nat → Nat → Levels → Levels
set key level levels = (key , level) ∷ remove key levels

reflexive : ∀ n → (n == n) ≡ true
reflexive zero = refl
reflexive (suc n) = reflexive n

-- The newest setting of a key is the one in force.
set-found : ∀ key level levels → lookup key (set key level levels) ≡ just level
set-found key level levels rewrite reflexive key = refl

-- Setting a key keeps no older level for it.
removed : ∀ key levels → lookup key (remove key levels) ≡ nothing
removed key [] = refl
removed key ((other , level) ∷ rest) with key == other in equal
... | true = removed key rest
... | false rewrite equal = removed key rest
