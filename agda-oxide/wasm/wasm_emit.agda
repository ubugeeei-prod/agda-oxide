{-# OPTIONS --safe --without-K #-}

module wasm_emit where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _<_; div-helper; mod-helper)

------------------------------------------------------------------------
-- Unsigned LEB128

-- Every index and count in the binary module is an unsigned LEB128
-- number: seven bits per byte, low group first, and the high bit of each
-- byte set when another byte follows. Code below models the encoder and a
-- decoder and checks that decoding the encoding gives the number back, on
-- the boundary cases of one, two and three bytes and on the example of the
-- WebAssembly specification. These are checked examples, not a proof for
-- every number.

_div128 : Nat → Nat
n div128 = div-helper 0 127 n 127

_mod128 : Nat → Nat
n mod128 = mod-helper 0 127 n 127

_∸_ : Nat → Nat → Nat
m ∸ zero = m
zero ∸ suc _ = zero
suc m ∸ suc n = m ∸ n

-- [fuel] bounds the number of bytes; 10 bytes hold any 64-bit number.
encode : Nat → Nat → List Nat
continue : Nat → Nat → Nat → List Nat

encode zero _ = []
encode (suc fuel) n = continue fuel n (n div128)

continue _ n zero = (n mod128) ∷ []
continue fuel n (suc rest) = (n mod128 + 128) ∷ encode fuel (suc rest)

byte : Bool → Nat → Nat → Nat
byte true b _ = b
byte false b rest = (b ∸ 128) + 128 * rest

decode : List Nat → Nat
decode [] = 0
decode (b ∷ bs) = byte (b < 128) b (decode bs)

leb : Nat → List Nat
leb n = encode 10 n

one-byte : leb 127 ≡ 127 ∷ []
one-byte = refl

two-bytes : leb 128 ≡ 128 ∷ 1 ∷ []
two-bytes = refl

specification-example : leb 624485 ≡ 229 ∷ 142 ∷ 38 ∷ []
specification-example = refl

round-trips : decode (leb 0) ≡ 0
round-trips = refl

round-trip-128 : decode (leb 128) ≡ 128
round-trip-128 = refl

round-trip-example : decode (leb 624485) ≡ 624485
round-trip-example = refl

round-trip-large : decode (leb 2097151) ≡ 2097151
round-trip-large = refl
