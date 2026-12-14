module cryptography where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _-_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- Classical ciphers, block cipher constructions and checksums, with the
-- algebraic facts that make them work: decryption inverts encryption,
-- the one-time pad can map any message to any ciphertext, Feistel
-- networks and CBC mode invert for every round function and block
-- cipher, parity catches every single-bit error, and a rolling hash
-- updates in constant time.
--
-- None of this is about computational security. Caesar ciphers fall to
-- trying all keys, parity is no cryptographic hash, and the proofs say
-- nothing about how hard any function is to invert.

------------------------------------------------------------------------
-- Preliminaries

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

------------------------------------------------------------------------
-- 1. Bits and the stream cipher

-- Bits, and exclusive or.
not : Bool → Bool
not true  = false
not false = true

_xor_ : Bool → Bool → Bool
true  xor b = not b
false xor b = b

xor-self : ∀ a b → (a xor b) xor b ≡ a
xor-self true  true  = refl
xor-self true  false = refl
xor-self false true  = refl
xor-self false false = refl

xor-swap : ∀ a b → a xor (a xor b) ≡ b
xor-swap true  true  = refl
xor-swap true  false = refl
xor-swap false b     = refl

-- Blocks of n bits.
data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

infixr 5 _∷_

infixl 6 _⊕_
_⊕_ : ∀ {n} → Vec Bool n → Vec Bool n → Vec Bool n
[]       ⊕ []       = []
(x ∷ xs) ⊕ (y ∷ ys) = (x xor y) ∷ (xs ⊕ ys)

⊕-self : ∀ {n} (m k : Vec Bool n) → (m ⊕ k) ⊕ k ≡ m
⊕-self []       []       = refl
⊕-self (x ∷ xs) (y ∷ ys) = cong₂ _∷_ (xor-self x y) (⊕-self xs ys)

⊕-swap : ∀ {n} (m c : Vec Bool n) → m ⊕ (m ⊕ c) ≡ c
⊕-swap []       []       = refl
⊕-swap (x ∷ xs) (y ∷ ys) = cong₂ _∷_ (xor-swap x y) (⊕-swap xs ys)

-- A stream cipher adds a key stream to the message. Decryption is the same
-- operation, because adding the key twice cancels.
encrypt decrypt : ∀ {n} → Vec Bool n → Vec Bool n → Vec Bool n
encrypt key message = message ⊕ key
decrypt key cipher  = cipher ⊕ key

correct : ∀ {n} (key message : Vec Bool n) → decrypt key (encrypt key message) ≡ message
correct key message = ⊕-self message key

-- The one-time pad hides the message: for every message and every
-- ciphertext of the same length there is a key, and so an equally likely
-- uniform key, that encrypts one to the other. The key is m ⊕ c.
pad : ∀ {n} (message cipher : Vec Bool n) → Σ (Vec Bool n) (λ key → encrypt key message ≡ cipher)
pad message cipher = message ⊕ cipher , ⊕-swap message cipher

------------------------------------------------------------------------
-- 2. Block ciphers

-- A Feistel network splits a block into halves and mixes one half with a
-- round function of the other. Every round can be undone whatever the
-- round function is: it need not be invertible itself.
record Block (n : Nat) : Set where
  constructor ⟨_∣_⟩
  field
    left right : Vec Bool n

Round : Nat → Set
Round n = Vec Bool n → Vec Bool n

round : ∀ {n} → Round n → Block n → Block n
round f ⟨ l ∣ r ⟩ = ⟨ r ∣ l ⊕ f r ⟩

unround : ∀ {n} → Round n → Block n → Block n
unround f ⟨ l ∣ r ⟩ = ⟨ r ⊕ f l ∣ l ⟩

unround-round : ∀ {n} (f : Round n) (b : Block n) → unround f (round f b) ≡ b
unround-round f ⟨ l ∣ r ⟩ = cong (λ x → ⟨ x ∣ r ⟩) (⊕-self l (f r))

-- A cipher with a key schedule: one round function per round.
infixr 5 _▸_
data Schedule (n : Nat) : Set where
  done : Schedule n
  _▸_  : Round n → Schedule n → Schedule n

feistel : ∀ {n} → Schedule n → Block n → Block n
feistel done      b = b
feistel (f ▸ fs)  b = feistel fs (round f b)

-- Decryption runs the rounds backwards.
unfeistel : ∀ {n} → Schedule n → Block n → Block n
unfeistel done     b = b
unfeistel (f ▸ fs) b = unround f (unfeistel fs b)

feistel-correct : ∀ {n} (ks : Schedule n) (b : Block n) → unfeistel ks (feistel ks b) ≡ b
feistel-correct done     b = refl
feistel-correct (f ▸ fs) b
  rewrite feistel-correct fs (round f b) = unround-round f b

-- Cipher block chaining for any block cipher with an inverse. Each
-- plaintext block is mixed with the previous ciphertext block (the
-- initialisation vector at first) before encryption.
record BlockCipher (B : Set) : Set where
  field
    _⊛_     : B → B → B
    ⊛-self  : ∀ x y → (x ⊛ y) ⊛ y ≡ x
    enc dec : B → B
    dec-enc : ∀ b → dec (enc b) ≡ b

module CBC {B : Set} (E : BlockCipher B) where
  open BlockCipher E using (_⊛_; ⊛-self; enc; dec; dec-enc)

  encrypt-cbc : B → List B → List B
  encrypt-cbc iv []       = []
  encrypt-cbc iv (m ∷ ms) = enc (m ⊛ iv) ∷ encrypt-cbc (enc (m ⊛ iv)) ms

  decrypt-cbc : B → List B → List B
  decrypt-cbc iv []       = []
  decrypt-cbc iv (c ∷ cs) = (dec c ⊛ iv) ∷ decrypt-cbc c cs

  cbc-correct : ∀ iv ms → decrypt-cbc iv (encrypt-cbc iv ms) ≡ ms
  cbc-correct iv []       = refl
  cbc-correct iv (m ∷ ms) =
    cong₂ _∷_ (trans (cong (_⊛ iv) (dec-enc (m ⊛ iv))) (⊛-self m iv))
              (cbc-correct (enc (m ⊛ iv)) ms)

-- A Feistel network is such a block cipher, whatever its rounds.
_⊞_ : ∀ {n} → Block n → Block n → Block n
⟨ l ∣ r ⟩ ⊞ ⟨ l′ ∣ r′ ⟩ = ⟨ l ⊕ l′ ∣ r ⊕ r′ ⟩

⊞-self : ∀ {n} (x y : Block n) → (x ⊞ y) ⊞ y ≡ x
⊞-self ⟨ l ∣ r ⟩ ⟨ l′ ∣ r′ ⟩ = cong₂ ⟨_∣_⟩ (⊕-self l l′) (⊕-self r r′)

feistel-cipher : ∀ {n} → Schedule n → BlockCipher (Block n)
feistel-cipher ks = record
  { _⊛_ = _⊞_ ; ⊛-self = ⊞-self
  ; enc = feistel ks ; dec = unfeistel ks ; dec-enc = feistel-correct ks }

------------------------------------------------------------------------
-- 3. Checksums and hashes

-- A parity checksum: the xor of all bits. It is not a secure hash, but it
-- detects every single-bit error.
parity : ∀ {n} → Vec Bool n → Bool
parity []       = false
parity (x ∷ xs) = x xor parity xs

data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)

flip : ∀ {n} → Fin n → Vec Bool n → Vec Bool n
flip zero    (x ∷ xs) = not x ∷ xs
flip (suc i) (x ∷ xs) = x ∷ flip i xs

xor-not : ∀ a b → a xor not b ≡ not (a xor b)
xor-not true  b = refl
xor-not false b = refl

not-not : ∀ b → b ≡ not (not b)
not-not true  = refl
not-not false = refl

detects : ∀ {n} (i : Fin n) (xs : Vec Bool n) → parity (flip i xs) ≡ not (parity xs)
detects zero    (true  ∷ xs) = not-not (parity xs)
detects zero    (false ∷ xs) = refl
detects (suc i) (x ∷ xs) rewrite detects i xs = xor-not x (parity xs)

-- A polynomial rolling hash in base B, by Horner's rule. Over the
-- naturals it is exact; Rabin–Karp computes the same recurrences modulo
-- a prime, where the identities below hold modulo that prime.
module Rolling (B : Nat) where
  horner : Nat → List Nat → Nat
  horner acc []      = acc
  horner acc (x ∷ w) = horner (acc * B + x) w

  hash : List Nat → Nat
  hash = horner 0

  _^_ : Nat → Nat → Nat
  b ^ zero  = 1
  b ^ suc n = b * (b ^ n)

  length : List Nat → Nat
  length []       = 0
  length (_ ∷ xs) = suc (length xs)

  infixr 5 _++_
  _++_ : List Nat → List Nat → List Nat
  []       ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  *-distribʳ : ∀ a b c → (a + b) * c ≡ a * c + b * c
  *-distribʳ zero    b c = refl
  *-distribʳ (suc a) b c = trans (cong (c +_) (*-distribʳ a b c)) (sym (+-assoc c (a * c) (b * c)))

  *-assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
  *-assoc zero    b c = refl
  *-assoc (suc a) b c = trans (*-distribʳ b (a * b) c) (cong (b * c +_) (*-assoc a b c))

  -- Appending a symbol multiplies by the base and adds it.
  append : ∀ acc w y → horner acc (w ++ y ∷ []) ≡ horner acc w * B + y
  append acc []      y = refl
  append acc (x ∷ w) y = append (acc * B + x) w y

  -- The accumulator contributes acc · Bⁿ for a word of length n.
  shift : ∀ acc w → horner acc w ≡ acc * (B ^ length w) + hash w
  shift acc []      = sym (trans (+-zero (acc * 1)) (*-one acc))
    where
      +-zero : ∀ n → n + 0 ≡ n
      +-zero zero    = refl
      +-zero (suc n) = cong suc (+-zero n)
      *-one : ∀ n → n * 1 ≡ n
      *-one zero    = refl
      *-one (suc n) = cong suc (*-one n)
  shift acc (x ∷ w) =
    trans (shift (acc * B + x) w)
    (trans (cong (_+ hash w) (*-distribʳ (acc * B) x (B ^ length w)))
    (trans (+-assoc (acc * B * (B ^ length w)) (x * (B ^ length w)) (hash w))
    (trans (cong (_+ (x * (B ^ length w) + hash w)) (*-assoc acc B (B ^ length w)))
           (cong (acc * (B ^ suc (length w)) +_) (sym (shift x w))))))

  -- So the leading symbol is worth x · Bⁿ ...
  leading : ∀ x w → hash (x ∷ w) ≡ x * (B ^ length w) + hash w
  leading x w = shift x w

  cancel : ∀ a b → (a + b) - a ≡ b
  cancel zero    b = refl
  cancel (suc a) b = cancel a b

  -- ... and sliding a window one symbol to the right takes one
  -- subtraction, one multiplication and one addition.
  roll : ∀ x w y → hash (w ++ y ∷ []) ≡ (hash (x ∷ w) - x * (B ^ length w)) * B + y
  roll x w y =
    trans (append 0 w y)
          (cong (λ h → h * B + y)
                (sym (trans (cong (_- x * (B ^ length w)) (leading x w))
                            (cancel (x * (B ^ length w)) (hash w)))))

module Decimal = Rolling 10

decimal : Decimal.hash (3 ∷ 1 ∷ 4 ∷ []) ≡ 314
decimal = refl

window : Decimal.hash (1 ∷ 4 ∷ 1 ∷ []) ≡ (314 - 3 * 100) * 10 + 1
window = refl

------------------------------------------------------------------------
-- 4. Caesar ciphers on ℤ/n

-- The letters of an n-letter alphabet are Fin n. `next` adds one modulo
-- n, and `prev` subtracts one; they are inverse to each other for every
-- alphabet size.
last : ∀ n → Fin (suc n)
last zero    = zero
last (suc n) = suc (last n)

inject : ∀ {n} → Fin n → Fin (suc n)
inject zero    = zero
inject (suc x) = suc (inject x)

wrap : ∀ {n} → Fin (suc n) → Fin (suc (suc n))
wrap zero    = zero
wrap (suc y) = suc (suc y)

next : ∀ {n} → Fin (suc n) → Fin (suc n)
next {zero}  zero    = zero
next {suc n} zero    = suc zero
next {suc n} (suc x) = wrap (next x)

prev : ∀ {n} → Fin (suc n) → Fin (suc n)
prev {n} zero = last n
prev (suc x)  = inject x

prev-next : ∀ {n} (x : Fin (suc n)) → prev (next x) ≡ x
prev-next {zero}  zero    = refl
prev-next {suc n} zero    = refl
prev-next {suc n} (suc y) with next y | prev-next y
... | zero  | p = cong suc p
... | suc z | p = cong suc p

next-last : ∀ n → next (last n) ≡ zero
next-last zero    = refl
next-last (suc n) = cong wrap (next-last n)

next-inject : ∀ {n} (y : Fin n) → next (inject y) ≡ suc y
next-inject {suc n} zero    = refl
next-inject {suc n} (suc y) = cong wrap (next-inject y)

next-prev : ∀ {n} (x : Fin (suc n)) → next (prev x) ≡ x
next-prev {n} zero = next-last n
next-prev (suc y)  = next-inject y

-- A Caesar cipher with key k shifts every letter k places.
shift unshift : ∀ {n} → Nat → Fin (suc n) → Fin (suc n)
shift zero    x = x
shift (suc k) x = shift k (next x)
unshift zero    x = x
unshift (suc k) x = prev (unshift k x)

unshift-shift : ∀ {n} k (x : Fin (suc n)) → unshift k (shift k x) ≡ x
unshift-shift zero    x = refl
unshift-shift (suc k) x = trans (cong prev (unshift-shift k (next x))) (prev-next x)

shift-unshift : ∀ {n} k (x : Fin (suc n)) → shift k (unshift k x) ≡ x
shift-unshift zero    x = refl
shift-unshift (suc k) x = trans (shift-next k (unshift k x)) (shift-unshift k x)
  where
    -- `shift k` commutes with one more step.
    shift-next : ∀ {n} k (y : Fin (suc n)) → shift k (next (prev y)) ≡ shift k y
    shift-next k y = cong (shift k) (next-prev y)

-- Two Caesar ciphers in a row are one Caesar cipher: composing them
-- adds no security.
shift-+ : ∀ {n} j k (x : Fin (suc n)) → shift (j + k) x ≡ shift k (shift j x)
shift-+ zero    k x = refl
shift-+ (suc j) k x = shift-+ j k (next x)

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

Letter : Set
Letter = Fin 26

caesar uncaesar : Nat → List Letter → List Letter
caesar   k = map (shift k)
uncaesar k = map (unshift k)

caesar-correct : ∀ k w → uncaesar k (caesar k w) ≡ w
caesar-correct k []      = refl
caesar-correct k (x ∷ w) = cong₂ _∷_ (unshift-shift k x) (caesar-correct k w)

-- Letters by their position: A is 0, Z is 25.
ch : Nat → Letter
ch k = shift k zero

hello : caesar 3 (ch 7 ∷ ch 4 ∷ ch 11 ∷ ch 11 ∷ ch 14 ∷ [])
      ≡ ch 10 ∷ ch 7 ∷ ch 14 ∷ ch 14 ∷ ch 17 ∷ []
hello = refl

-- Shifting by 26 is the identity. This is checked letter by letter, by
-- evaluating a decision over all 26 letters.
_==_ : ∀ {n} → Fin n → Fin n → Bool
zero  == zero  = true
suc x == suc y = x == y
_     == _     = false

==-sound : ∀ {n} (x y : Fin n) → (x == y) ≡ true → x ≡ y
==-sound zero    zero    p = refl
==-sound (suc x) (suc y) p = cong suc (==-sound x y p)
==-sound zero    (suc y) ()
==-sound (suc x) zero    ()

_∧_ : Bool → Bool → Bool
true  ∧ b = b
false ∧ b = false

every : ∀ {n} → (Fin n → Bool) → Bool
every {zero}  p = true
every {suc n} p = p zero ∧ every (λ x → p (suc x))

every-sound : ∀ {n} (p : Fin n → Bool) → every p ≡ true → ∀ x → p x ≡ true
every-sound {suc n} p e zero    with p zero
... | true  = refl
every-sound {suc n} p () zero | false
every-sound {suc n} p e (suc x) with p zero
... | true  = every-sound (λ y → p (suc y)) e x
every-sound {suc n} p () (suc x) | false

period : ∀ (x : Letter) → shift 26 x ≡ x
period x = ==-sound (shift 26 x) x (every-sound (λ y → shift 26 y == y) refl x)

------------------------------------------------------------------------
-- Examples

-- Two rounds whose round functions are not invertible.
crush : Round 2
crush _ = true ∷ true ∷ []

nudge : Round 2
nudge (a ∷ b ∷ []) = (a xor b) ∷ a ∷ []

block : Block 2
block = ⟨ true ∷ false ∷ [] ∣ false ∷ false ∷ [] ⟩

scrambled : feistel (crush ▸ nudge ▸ done) block ≡ ⟨ false ∷ true ∷ [] ∣ true ∷ false ∷ [] ⟩
scrambled = refl

restored : unfeistel (crush ▸ nudge ▸ done) (feistel (crush ▸ nudge ▸ done) block) ≡ block
restored = refl

-- The same rounds in CBC mode over three blocks.
module FeistelCBC = CBC (feistel-cipher (crush ▸ nudge ▸ done))

blocks : List (Block 2)
blocks = block ∷ block ∷ ⟨ false ∷ true ∷ [] ∣ true ∷ true ∷ [] ⟩ ∷ []

iv : Block 2
iv = ⟨ true ∷ true ∷ [] ∣ false ∷ true ∷ [] ⟩

chained : FeistelCBC.decrypt-cbc iv (FeistelCBC.encrypt-cbc iv blocks) ≡ blocks
chained = refl
