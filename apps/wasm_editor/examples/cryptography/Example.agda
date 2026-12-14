module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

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
