{-# OPTIONS --safe --without-K #-}

module lower_unary where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- Both artifacts have an inclusive byte limit. Report the arena of
-- the very plan that supplied the bytes, only on successful emission.
record Artifact : Set where
  constructor artifact
  field
    bytes arena : Nat

capacity : Bool → Nat → Nat
capacity false _ = zero
capacity true n = n

fits : Nat → Nat → Bool
fits zero _ = true
fits (suc _) zero = false
fits (suc n) (suc m) = fits n m

publish : Bool → Nat → Nat → Nat → Maybe Artifact
publish heap arena bytes limit with fits bytes limit
... | true = just (artifact bytes (capacity heap arena))
... | false = nothing

inclusive : ∀ n → fits n n ≡ true
inclusive zero = refl
inclusive (suc n) = inclusive n

too-long : ∀ n → fits (suc n) n ≡ false
too-long zero = refl
too-long (suc n) = too-long n

at-limit : ∀ heap arena n →
  publish heap arena n n ≡ just (artifact n (capacity heap arena))
at-limit heap arena n rewrite inclusive n = refl

no-prefix : ∀ heap arena n → publish heap arena (suc n) n ≡ nothing
no-prefix heap arena n rewrite too-long n = refl
