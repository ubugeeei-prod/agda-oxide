{-# OPTIONS --safe --without-K #-}

module sample_cost where

open import Agda.Builtin.Nat using (Nat; _*_; _+_; _-_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The fixture alternates two complete periodic populations. Given one
-- rotation through all residues, compute each expected aggregate directly.
population starts : Nat
population = 2097152
starts = 64

net : Nat → Nat
net hits = (6 * hits) - (population + 32 * starts)

losing : net 262144 ≡ 0
losing = refl

winning : net 524288 ≡ 1046528
winning = refl

-- At stride 256 each lane samples once per 512 dispatches. Its 4096
-- probes include 512 or 1024 hits, depending on the period in use.
scaled : 8 * (net (512 * 512) + net (1024 * 512)) ≡ 8372224
scaled = refl
