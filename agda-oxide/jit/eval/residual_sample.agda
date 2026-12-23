{-# OPTIONS --safe --without-K #-}

module residual_sample where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
open import admission using (beats; larger; _≤_; z≤n; s≤s)
open import residual using (both)

-- The two projections include opposite prices for an incomplete
-- final pair. For a fixed population and startup count, pricing gives
-- one cutoff. Results between the projections cannot reverse agreement.
-- There is no assumption that the true population lies between them.
try : ∀ {low n} cutoff → low ≤ n →
      beats low cutoff ≡ true → beats n cutoff ≡ true
try cutoff z≤n ()
try zero (s≤s _) _ = refl
try (suc cutoff) (s≤s p) win = try cutoff p win

withhold : ∀ {n high} cutoff → n ≤ high →
           beats high cutoff ≡ false → beats n cutoff ≡ false
withhold cutoff z≤n _ = refl
withhold zero (s≤s _) ()
withhold (suc cutoff) (s≤s p) loss = withhold cutoff p loss

-- Each element is the inclusive last reached slot. The same
-- subtraction counts visits and nonempty phases, using phase maxima.
module Shared where
  entries : List Nat → Nat
  entries [] = zero
  entries (_ ∷ xs) = suc (entries xs)

  omitted reached : Nat → List Nat → Nat
  omitted i [] = zero
  omitted i (x ∷ xs) with beats i x
  ... | true = suc (omitted i xs)
  ... | false = omitted i xs

  reached i [] = zero
  reached i (x ∷ xs) with beats i x
  ... | true = reached i xs
  ... | false = suc (reached i xs)

  shift : ∀ x y → suc (x + y) ≡ x + suc y
  shift zero y = refl
  shift (suc x) y rewrite shift x y = refl

  split : ∀ i xs → entries xs ≡ omitted i xs + reached i xs
  split i [] = refl
  split i (x ∷ xs) with beats i x
  ... | true rewrite split i xs = refl
  ... | false rewrite split i xs = shift (omitted i xs) (reached i xs)

  cancel : ∀ x y → (x + y) - x ≡ y
  cancel zero y = refl
  cancel (suc x) y = cancel x y

  recover : ∀ i xs → entries xs - omitted i xs ≡ reached i xs
  recover i xs rewrite split i xs = cancel (omitted i xs) (reached i xs)

  -- Extending a phase leaves a slot unvisited exactly when both
  -- the earlier maximum and the new dispatch fall short.
  absent : ∀ i x y → beats i (larger x y) ≡ both (beats i x) (beats i y)
  absent zero x y = refl
  absent (suc i) zero y = refl
  absent (suc i) (suc x) zero with beats i x
  ... | false = refl
  ... | true = refl
  absent (suc i) (suc x) (suc y) = absent i x y
