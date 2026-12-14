{-# OPTIONS --safe --without-K #-}

module highlight where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of the semantic token encoding. A token's line and start are sent
-- relative to the previous token: the line difference, and the start
-- difference on the same line or the start itself on a later line. For
-- tokens in source order, decoding gives back every position. highlight.ml
-- encodes UTF-16 positions this way; highlight_test.ml decodes its replies.
-- This model does not prove that implementation.

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

record Position : Set where
  constructor at
  field
    line : Nat
    character : Nat

if_then_else_ : Bool → Nat → Nat → Nat
if true then x else _ = x
if false then _ else y = y

encode : Position → Position → Position
encode (at pl pc) (at l c) =
  at (l - pl) (if (l - pl) == 0 then c - pc else c)

decode : Position → Position → Position
decode (at pl pc) (at dl dc) = at (pl + dl) (if dl == 0 then pc + dc else dc)

-- A token follows the previous one on its line, or starts on a later line.
data Follows (pl pc : Nat) : Position → Set where
  same-line : ∀ {c} → pc ≤ c → Follows pl pc (at pl c)
  later-line : ∀ {l c} → suc pl ≤ l → Follows pl pc (at l c)

+-zero : ∀ n → n + 0 ≡ n
+-zero zero = refl
+-zero (suc n) rewrite +-zero n = refl

n-n : ∀ n → n - n ≡ 0
n-n zero = refl
n-n (suc n) = n-n n

plus-minus : ∀ {a b} → a ≤ b → a + (b - a) ≡ b
plus-minus {b = b} z≤n = refl
plus-minus (s≤s le) rewrite plus-minus le = refl

≤-step : ∀ {a b} → suc a ≤ b → a ≤ b
≤-step {zero} _ = z≤n
≤-step {suc a} (s≤s le) = s≤s (≤-step le)

later-nonzero : ∀ {a b} → suc a ≤ b → ((b - a) == 0) ≡ false
later-nonzero {zero} (s≤s _) = refl
later-nonzero {suc a} (s≤s le) = later-nonzero le

cong-at : ∀ {l l′ c c′} → l ≡ l′ → c ≡ c′ → at l c ≡ at l′ c′
cong-at refl refl = refl

-- Decoding one encoded token gives back its position.
round-trip :
  ∀ pl pc p → Follows pl pc p → decode (at pl pc) (encode (at pl pc) p) ≡ p
round-trip pl pc (at .pl c) (same-line le)
  rewrite n-n pl | +-zero pl | plus-minus le = refl
round-trip pl pc (at l c) (later-line le)
  rewrite later-nonzero le | plus-minus (≤-step le) = refl

-- Tokens in source order, each following the one before.
data Ordered : Position → List Position → Set where
  done : ∀ {p} → Ordered p []
  next : ∀ {p q qs} →
    Follows (Position.line p) (Position.character p) q →
    Ordered q qs → Ordered p (q ∷ qs)

encode-all : Position → List Position → List Position
encode-all p [] = []
encode-all p (q ∷ qs) = encode p q ∷ encode-all q qs

decode-all : Position → List Position → List Position
decode-all p [] = []
decode-all p (d ∷ ds) = decode p d ∷ decode-all (decode p d) ds

cong-∷ : ∀ {x y : Position} {xs ys} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
cong-∷ refl refl = refl

-- The relative encoding of tokens in source order loses nothing.
decode-encode :
  ∀ p qs → Ordered p qs → decode-all p (encode-all p qs) ≡ qs
decode-encode p [] done = refl
decode-encode (at pl pc) (q ∷ qs) (next follows rest)
  rewrite round-trip pl pc q follows = cong-∷ refl (decode-encode q qs rest)
