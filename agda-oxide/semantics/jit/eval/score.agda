{-# OPTIONS --safe --without-K #-}

module score where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import admission using (beats)

-- Use a common offset on the high words to include a pending fee.
-- The base is one above the largest low word. This arithmetic model
-- starts after the machine carry and remainder have been identified.
value : Nat → Nat → Nat → Nat
value base zero low = low
value base (suc high) low = base + value base high low

carry : ∀ base high low →
        value base high (base + low) ≡ value base (suc high) low
carry base zero low = refl
carry base (suc high) low rewrite carry base high low = refl

lex : Nat → Nat → Nat → Nat → Bool
lex zero x zero y = beats x y
lex zero x (suc b) y = false
lex (suc a) x zero y = true
lex (suc a) x (suc b) y = lex a x b y

cancel : ∀ n x y → beats (n + x) (n + y) ≡ beats x y
cancel zero x y = refl
cancel (suc n) x y = cancel n x y

higher : ∀ n low extra → beats n low ≡ true → beats (n + extra) low ≡ true
higher zero low extra ()
higher (suc n) zero extra p = refl
higher (suc n) (suc low) extra p = higher n low extra p

lower : ∀ n low extra → beats n low ≡ true → beats low (n + extra) ≡ false
lower zero low extra ()
lower (suc n) zero extra p = refl
lower (suc n) (suc low) extra p = lower n low extra p

comparison : ∀ base a x b y → beats base x ≡ true → beats base y ≡ true →
             beats (value base a x) (value base b y) ≡ lex a x b y
comparison base zero x zero y px py = refl
comparison base zero x (suc b) y px py = lower base x (value base b y) px
comparison base (suc a) x zero y px py = higher base y (value base a x) py
comparison base (suc a) x (suc b) y px py
  rewrite cancel base (value base a x) (value base b y) =
    comparison base a x b y px py
