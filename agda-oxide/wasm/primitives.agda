{-# OPTIONS --safe --without-K #-}

module primitives where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; _+_; _<_)
open import wasm_emit using (of-payload)

-- [primNatToChar] on a code point: a surrogate becomes U+FFFD. The
-- emitter tests the top 21 bits, 0xfffff800, against 0xd800, which holds
-- for the numbers from 0xd800 to 0xdfff.
between : Bool → Bool → Bool
between true _ = false
between false below-end = below-end

surrogate : Nat → Bool
surrogate n = between (n < 55296) (n < 57344)

replace : Bool → Nat → Nat
replace true _ = 65533
replace false n = n

scalar : Nat → Nat
scalar n = replace (surrogate n) n

before-surrogates : scalar 55295 ≡ 55295
before-surrogates = refl

first-surrogate : scalar 55296 ≡ 65533
first-surrogate = refl

last-surrogate : scalar 57343 ≡ 65533
last-surrogate = refl

after-surrogates : scalar 57344 ≡ 57344
after-surrogates = refl

-- Replacing a scalar value again changes nothing: the replacement itself
-- is no surrogate.
replacement-stable : ∀ replaced n → scalar n ≡ n →
                     scalar (replace replaced n) ≡ replace replaced n
replacement-stable true n stable = refl
replacement-stable false n stable = stable

-- [primCharToNat] adds the bias of a small natural to the code point.
char-to-nat : ∀ code → of-payload (2 + code) ≡ code
char-to-nat code = refl
