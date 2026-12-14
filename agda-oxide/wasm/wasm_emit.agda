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

------------------------------------------------------------------------
-- UTF-16 code units

-- Both string representations hold UTF-16 code units. A code point above
-- U+FFFF is written as a high surrogate, 0xD800 plus the top ten bits of
-- c - 0x10000, followed by a low surrogate, 0xDC00 plus the bottom ten
-- bits. Decoding a high surrogate followed by a low one, as [decode] in
-- the emitter does, combines them. The checks below cover the first and
-- last code point of each width and an example from the tests; they are
-- checked examples, not a proof for every code point.

_div1024 : Nat → Nat
n div1024 = div-helper 0 1023 n 1023

_mod1024 : Nat → Nat
n mod1024 = mod-helper 0 1023 n 1023

surrogates : Nat → List Nat
surrogates c = (55296 + ((c ∸ 65536) div1024))
             ∷ (56320 + ((c ∸ 65536) mod1024)) ∷ []

pick : Bool → Nat → List Nat
pick true c = c ∷ []
pick false c = surrogates c

units : Nat → List Nat
units c = pick (c < 65536) c

combine : Nat → Nat → Nat
combine high low = (high ∸ 55296) * 1024 + (low ∸ 56320) + 65536

-- Reads the code point back from its units.
code-point : List Nat → Nat
code-point (c ∷ []) = c
code-point (high ∷ low ∷ _) = combine high low
code-point [] = 0

basic-last : units 65535 ≡ 65535 ∷ []
basic-last = refl

astral-first : units 65536 ≡ 55296 ∷ 56320 ∷ []
astral-first = refl

astral-last : units 1114111 ≡ 56319 ∷ 57343 ∷ []
astral-last = refl

double-struck-a : units 120120 ≡ 55349 ∷ 56632 ∷ []
double-struck-a = refl

reads-back-first : code-point (units 65536) ≡ 65536
reads-back-first = refl

reads-back-last : code-point (units 1114111) ≡ 1114111
reads-back-last = refl

reads-back-example : code-point (units 120120) ≡ 120120
reads-back-example = refl

reads-back-basic : code-point (units 233) ≡ 233
reads-back-basic = refl

------------------------------------------------------------------------
-- Naturals

-- A natural below [small-limit] is an i31ref of its [payload] n + 2, a
-- natural below 2⁶³ a struct of one i64, and a larger one a struct of
-- base-2³² limbs, least significant first. Booleans take the payloads 0
-- and 1 and characters set bit 30, so a small natural meets neither, and
-- the payload decodes back for every n. The fast paths of the runtime
-- compute on payloads directly; the proofs below show the successor,
-- predecessor and sum they use. The representation the runtime picks and
-- the limb operations are checked on examples at each boundary, not
-- proved for every natural.

data Representation : Set where
  small word big : Representation

two30 two32 two63 : Nat
two30 = 1073741824
two32 = 4294967296
two63 = 9223372036854775808

small-limit : Nat
small-limit = two30 ∸ 2

payload : Nat → Nat
payload n = suc (suc n)

of-payload : Nat → Nat
of-payload e = e ∸ 2

of-payload-payload : (n : Nat) → of-payload (payload n) ≡ n
of-payload-payload n = refl

payload-not-boolean : (n : Nat) → (payload n < 2) ≡ false
payload-not-boolean n = refl

-- The largest small natural's payload is below bit 30, the character mark.
largest-payload-unmarked : (payload (small-limit ∸ 1) < two30) ≡ true
largest-payload-unmarked = refl

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

+-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

payload-suc : (n : Nat) → suc (payload n) ≡ payload (suc n)
payload-suc n = refl

payload-pred : (n : Nat) → payload (suc n) ∸ 1 ≡ payload n
payload-pred n = refl

-- The sum of two small naturals' payloads, less 2, is the sum's payload.
payload-add : (x y : Nat) → (payload x + payload y) ∸ 2 ≡ payload (x + y)
payload-add x y = trans (+-suc x (suc y)) (cong suc (+-suc x y))

pick-representation : Bool → Bool → Representation
pick-representation true _ = small
pick-representation false true = word
pick-representation false false = big

representation : Nat → Representation
representation n = pick-representation (n < small-limit) (n < two63)

last-small : representation (small-limit ∸ 1) ≡ small
last-small = refl

first-word : representation small-limit ≡ word
first-word = refl

last-word : representation (two63 ∸ 1) ≡ word
last-word = refl

first-big : representation two63 ≡ big
first-big = refl

-- Limbs, least significant first.
value : List Nat → Nat
value [] = 0
value (l ∷ ls) = l + two32 * value ls

low : Nat → Nat
low n = mod-helper 0 4294967295 n 4294967295

high : Nat → Nat
high n = div-helper 0 4294967295 n 4294967295

head0 : List Nat → Nat
head0 [] = 0
head0 (x ∷ _) = x

tail0 : List Nat → List Nat
tail0 [] = []
tail0 (_ ∷ xs) = xs

-- [limbs add]: [k] limbs of the sum with carry [c], reading missing limbs
-- as 0.
add-limbs : Nat → Nat → List Nat → List Nat → List Nat
add-limbs zero _ _ _ = []
add-limbs (suc k) c xs ys =
  low t ∷ add-limbs k (high t) (tail0 xs) (tail0 ys)
  where
  t = head0 xs + head0 ys + c

-- [limbs sub]: [k] limbs of the difference with borrow [b].
sub-limbs : Nat → Nat → List Nat → List Nat → List Nat
sub-step : Nat → Bool → Nat → Nat → List Nat → List Nat → List Nat

sub-limbs zero _ _ _ = []
sub-limbs (suc k) b xs ys =
  sub-step k (head0 xs < head0 ys + b) (head0 xs) (head0 ys + b) xs ys

sub-step k true x y xs ys = (x + two32 ∸ y) ∷ sub-limbs k 1 (tail0 xs) (tail0 ys)
sub-step k false x y xs ys = (x ∸ y) ∷ sub-limbs k 0 (tail0 xs) (tail0 ys)

two64-limbs : List Nat
two64-limbs = 0 ∷ 0 ∷ 1 ∷ []

two64-value : value two64-limbs ≡ 18446744073709551616
two64-value = refl

carries-into-a-third-limb :
  add-limbs 3 0 (4294967295 ∷ 4294967295 ∷ []) (1 ∷ []) ≡ two64-limbs
carries-into-a-third-limb = refl

borrows-across-two-limbs :
  sub-limbs 3 0 two64-limbs (1 ∷ []) ≡ 4294967295 ∷ 4294967295 ∷ 0 ∷ []
borrows-across-two-limbs = refl

difference-value :
  value (sub-limbs 3 0 two64-limbs (1 ∷ [])) ≡ 18446744073709551615
difference-value = refl
