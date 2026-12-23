{-# OPTIONS --safe --without-K #-}

module dump_rows where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

-- A rendered atom stands for a byte emitted literally or as a quoted escape.
-- The concrete escape spellings are modelled in the last section; the
-- native tests cover the complete snapshot layout.

data Atom : Set where
  literal escaped : ℕ → Atom

encode : Bool → ℕ → Atom
encode false byte = literal byte
encode true byte = escaped byte

decode : Atom → ℕ
decode (literal byte) = byte
decode (escaped byte) = byte

encode-order : (ℕ → Bool) → List ℕ → List Atom
encode-order escape [] = []
encode-order escape (byte ∷ rest) =
  encode (escape byte) byte ∷ encode-order escape rest

decode-order : List Atom → List ℕ
decode-order [] = []
decode-order (atom ∷ rest) = decode atom ∷ decode-order rest

decode-encode : ∀ flag byte → decode (encode flag byte) ≡ byte
decode-encode false byte = refl
decode-encode true byte = refl

ordered-roundtrip : ∀ escape bytes →
  decode-order (encode-order escape bytes) ≡ bytes
ordered-roundtrip escape [] = refl
ordered-roundtrip escape (byte ∷ rest)
  rewrite decode-encode (escape byte) byte | ordered-roundtrip escape rest = refl

-- Each appended fragment consumes its byte count from the available budget.

remaining : ℕ → ℕ → Maybe ℕ
remaining budget zero = just budget
remaining zero (suc bytes) = nothing
remaining (suc budget) (suc bytes) = remaining budget bytes

accounts-for-output : ∀ budget bytes left →
  remaining budget bytes ≡ just left → bytes + left ≡ budget
accounts-for-output budget zero .budget refl = refl
accounts-for-output zero (suc bytes) left ()
accounts-for-output (suc budget) (suc bytes) left fits
  rewrite accounts-for-output budget bytes left fits = refl

------------------------------------------------------------------------
-- Quoted byte strings read back exactly

-- `quoted` writes `"`, then each byte: printable ASCII other than `"` and
-- `\` literally, `\"`, `\\`, `\r`, `\n`, `\t` for those bytes, and `\xHH`
-- with lowercase hex digits for every other byte, then `"`. Runs of
-- literal bytes are appended as slices, which concatenates the same
-- characters. The model proves that a reader that stops at the first
-- unescaped `"` recovers the bytes and the text after the closing quote,
-- so a snapshot line never ends a quoted token early and never merges two
-- byte strings.

open import Agda.Builtin.Nat using (_==_; _*_; _-_; div-helper; mod-helper)
  renaming (_<_ to _<ᵇ_)

_∨_ : Bool → Bool → Bool
true ∨ right = true
false ∨ right = right

infix 0 if_then_else_
if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true then yes else no = yes
if false then yes else no = no

hex-digit : ℕ → ℕ
hex-digit digit = if digit <ᵇ 10 then 48 + digit else 87 + digit

hex-value : ℕ → ℕ
hex-value code = if code <ᵇ 58 then code - 48 else code - 87

escaped? : ℕ → Bool
escaped? byte = (byte <ᵇ 32) ∨ ((126 <ᵇ byte) ∨ ((byte == 34) ∨ (byte == 92)))

infixr 5 _++_
_++_ : List ℕ → List ℕ → List ℕ
[] ++ right = right
(head ∷ left) ++ right = head ∷ (left ++ right)

-- The escape chosen by the comparisons with `"`, `\`, CR, LF, and tab.
escape-with : Bool → Bool → Bool → Bool → Bool → ℕ → List ℕ
escape-with true _ _ _ _ byte = 92 ∷ 34 ∷ []
escape-with false true _ _ _ byte = 92 ∷ 92 ∷ []
escape-with false false true _ _ byte = 92 ∷ 114 ∷ []
escape-with false false false true _ byte = 92 ∷ 110 ∷ []
escape-with false false false false true byte = 92 ∷ 116 ∷ []
escape-with false false false false false byte =
  92 ∷ 120 ∷ hex-digit (div-helper 0 15 byte 15) ∷
    hex-digit (mod-helper 0 15 byte 15) ∷ []

escape : ℕ → List ℕ
escape byte =
  escape-with (byte == 34) (byte == 92) (byte == 13) (byte == 10) (byte == 9)
    byte

quote-bytes : List ℕ → List ℕ
quote-bytes [] = []
quote-bytes (byte ∷ rest) =
  (if escaped? byte then escape byte else (byte ∷ [])) ++ quote-bytes rest

infixr 4 _,_
data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

-- Read one escape after `\`.
read-escape : List ℕ → Maybe (ℕ × List ℕ)
read-escape [] = nothing
read-escape (code ∷ rest) =
  if code == 34 then just (34 , rest) else
  if code == 92 then just (92 , rest) else
  if code == 114 then just (13 , rest) else
  if code == 110 then just (10 , rest) else
  if code == 116 then just (9 , rest) else
  if code == 120 then hex rest else nothing
  where
  hex : List ℕ → Maybe (ℕ × List ℕ)
  hex (high ∷ low ∷ rest) = just (hex-value high * 16 + hex-value low , rest)
  hex _ = nothing

prepend : ℕ → Maybe (List ℕ × List ℕ) → Maybe (List ℕ × List ℕ)
prepend byte nothing = nothing
prepend byte (just (bytes , after)) = just ((byte ∷ bytes) , after)

-- Read quoted bytes up to the first unescaped `"`, with fuel for the
-- number of characters.
read-body : ℕ → List ℕ → Maybe (List ℕ × List ℕ)
read-body fuel [] = nothing
read-body zero (code ∷ rest) = nothing
read-body (suc fuel) (code ∷ rest) =
  if code == 34 then just ([] , rest) else
  if code == 92 then unescape (read-escape rest) else
  prepend code (read-body fuel rest)
  where
  unescape : Maybe (ℕ × List ℕ) → Maybe (List ℕ × List ℕ)
  unescape nothing = nothing
  unescape (just (byte , after)) = prepend byte (read-body fuel after)

_∧_ : Bool → Bool → Bool
true ∧ right = right
false ∧ right = false

data _⊎_ (A B : Set) : Set where
  left : A → A ⊎ B
  right : B → A ⊎ B

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl equal = equal

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero equal = refl
==-sound (suc m) (suc n) equal = cong suc (==-sound m n equal)

-- The hex escape of a byte reads back as that byte. Checked for all 256
-- bytes by evaluation.
hex-round : ℕ → Bool
hex-round byte =
  hex-value (hex-digit (div-helper 0 15 byte 15)) * 16 +
  hex-value (hex-digit (mod-helper 0 15 byte 15)) == byte

all-below : ℕ → Bool
all-below zero = true
all-below (suc n) = all-below n ∧ hex-round n

∧-left : ∀ left {right} → (left ∧ right) ≡ true → left ≡ true
∧-left true equal = refl

∧-right : ∀ left {right} → (left ∧ right) ≡ true → right ≡ true
∧-right true equal = equal

below-suc : ∀ byte n → (byte <ᵇ suc n) ≡ true →
  ((byte == n) ≡ true) ⊎ ((byte <ᵇ n) ≡ true)
below-suc zero zero below = left refl
below-suc zero (suc n) below = right refl
below-suc (suc byte) zero ()
below-suc (suc byte) (suc n) below = below-suc byte n below

all-below-sound : ∀ n byte → all-below n ≡ true → (byte <ᵇ n) ≡ true →
  hex-round byte ≡ true
all-below-sound (suc n) byte checked below with below-suc byte n below
... | left same rewrite ==-sound byte n same = ∧-right (all-below n) checked
... | right smaller =
  all-below-sound n byte (∧-left (all-below n) checked) smaller

every-byte : all-below 256 ≡ true
every-byte = refl

hex-reads-back : ∀ byte → (byte <ᵇ 256) ≡ true →
  hex-value (hex-digit (div-helper 0 15 byte 15)) * 16 +
  hex-value (hex-digit (mod-helper 0 15 byte 15)) ≡ byte
hex-reads-back byte below =
  ==-sound _ byte (all-below-sound 256 byte every-byte below)

-- Bytes of the input.
data Octets : List ℕ → Set where
  [] : Octets []
  _∷_ : ∀ {byte rest} → (byte <ᵇ 256) ≡ true → Octets rest →
    Octets (byte ∷ rest)

length : List ℕ → ℕ
length [] = zero
length (head ∷ tail) = suc (length tail)

++-assoc : ∀ xs ys zs → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

∨-false-left : ∀ left {right} → (left ∨ right) ≡ false → left ≡ false
∨-false-left false equal = refl

∨-false-right : ∀ left {right} → (left ∨ right) ≡ false → right ≡ false
∨-false-right false equal = equal

-- One escaped byte is read in one step.
escape-step : ∀ fuel byte rest e₃₄ e₉₂ e₁₃ e₁₀ e₉ → (byte <ᵇ 256) ≡ true →
  (byte == 34) ≡ e₃₄ → (byte == 92) ≡ e₉₂ → (byte == 13) ≡ e₁₃ →
  (byte == 10) ≡ e₁₀ → (byte == 9) ≡ e₉ →
  read-body (suc fuel) (escape-with e₃₄ e₉₂ e₁₃ e₁₀ e₉ byte ++ rest) ≡
    prepend byte (read-body fuel rest)
escape-step fuel byte rest true _ _ _ _ below is _ _ _ _ =
  cong (λ value → prepend value (read-body fuel rest)) (sym (==-sound byte 34 is))
escape-step fuel byte rest false true _ _ _ below _ is _ _ _ =
  cong (λ value → prepend value (read-body fuel rest)) (sym (==-sound byte 92 is))
escape-step fuel byte rest false false true _ _ below _ _ is _ _ =
  cong (λ value → prepend value (read-body fuel rest)) (sym (==-sound byte 13 is))
escape-step fuel byte rest false false false true _ below _ _ _ is _ =
  cong (λ value → prepend value (read-body fuel rest)) (sym (==-sound byte 10 is))
escape-step fuel byte rest false false false false true below _ _ _ _ is =
  cong (λ value → prepend value (read-body fuel rest)) (sym (==-sound byte 9 is))
escape-step fuel byte rest false false false false false below _ _ _ _ _ =
  cong (λ value → prepend value (read-body fuel rest)) (hex-reads-back byte below)

plain-quotes : ∀ byte → escaped? byte ≡ false →
  ((byte == 34) ∨ (byte == 92)) ≡ false
plain-quotes byte plain =
  ∨-false-right (126 <ᵇ byte) (∨-false-right (byte <ᵇ 32) plain)

plain-not-quote : ∀ byte → escaped? byte ≡ false → (byte == 34) ≡ false
plain-not-quote byte plain = ∨-false-left (byte == 34) (plain-quotes byte plain)

plain-not-backslash : ∀ byte → escaped? byte ≡ false → (byte == 92) ≡ false
plain-not-backslash byte plain =
  ∨-false-right (byte == 34) (plain-quotes byte plain)

-- One literal byte is read in one step.
literal-step : ∀ fuel byte rest → escaped? byte ≡ false →
  read-body (suc fuel) (byte ∷ rest) ≡ prepend byte (read-body fuel rest)
literal-step fuel byte rest plain
  with byte == 34 | plain-not-quote byte plain
     | byte == 92 | plain-not-backslash byte plain
... | false | refl | false | refl = refl

-- The quoted bytes followed by the closing quote read back as the bytes,
-- and the reader stops exactly after that quote.
quote-reads-back : ∀ bytes rest extra → Octets bytes →
  read-body (length bytes + suc extra) (quote-bytes bytes ++ (34 ∷ rest)) ≡
    just (bytes , rest)
quote-reads-back [] rest extra [] = refl
quote-reads-back (byte ∷ bytes) rest extra (below ∷ octets)
  with escaped? byte in kind
... | true =
  trans (cong (read-body (suc (length bytes + suc extra)))
          (++-assoc (escape byte) (quote-bytes bytes) (34 ∷ rest)))
    (trans (escape-step (length bytes + suc extra) byte
              (quote-bytes bytes ++ (34 ∷ rest))
              (byte == 34) (byte == 92) (byte == 13) (byte == 10) (byte == 9)
              below refl refl refl refl refl)
      (cong (prepend byte) (quote-reads-back bytes rest extra octets)))
... | false =
  trans (literal-step (length bytes + suc extra) byte
          (quote-bytes bytes ++ (34 ∷ rest)) kind)
    (cong (prepend byte) (quote-reads-back bytes rest extra octets))

_ : quote-bytes (65 ∷ 34 ∷ 10 ∷ 0 ∷ 255 ∷ [])
      ≡ 65 ∷ 92 ∷ 34 ∷ 92 ∷ 110 ∷ 92 ∷ 120 ∷ 48 ∷ 48 ∷ 92 ∷ 120 ∷ 102 ∷ 102 ∷ []
_ = refl

-- Quoting only lengthens: each byte becomes one or more characters.
+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-assoc : ∀ m n k → (m + n) + k ≡ m + (n + k)
+-assoc zero n k = refl
+-assoc (suc m) n k = cong suc (+-assoc m n k)

+-zero : ∀ m → m + zero ≡ m
+-zero zero = refl
+-zero (suc m) = cong suc (+-zero m)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

length-++ : ∀ xs ys → length (xs ++ ys) ≡ length xs + length ys
length-++ [] ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

escape-nonempty : ∀ e₃₄ e₉₂ e₁₃ e₁₀ e₉ byte →
  length (escape-with e₃₄ e₉₂ e₁₃ e₁₀ e₉ byte) ≡
    suc (pred (length (escape-with e₃₄ e₉₂ e₁₃ e₁₀ e₉ byte)))
escape-nonempty true _ _ _ _ byte = refl
escape-nonempty false true _ _ _ byte = refl
escape-nonempty false false true _ _ byte = refl
escape-nonempty false false false true _ byte = refl
escape-nonempty false false false false true byte = refl
escape-nonempty false false false false false byte = refl

piece-nonempty : ∀ flag byte →
  length (if flag then escape byte else (byte ∷ [])) ≡
    suc (pred (length (if flag then escape byte else (byte ∷ []))))
piece-nonempty true byte =
  escape-nonempty (byte == 34) (byte == 92) (byte == 13) (byte == 10)
    (byte == 9) byte
piece-nonempty false byte = refl

widening : List ℕ → ℕ
widening [] = zero
widening (byte ∷ rest) =
  pred (length (if escaped? byte then escape byte else (byte ∷ []))) +
    widening rest

quote-length : ∀ bytes →
  length (quote-bytes bytes) ≡ length bytes + widening bytes
quote-length [] = refl
quote-length (byte ∷ rest) =
  trans (length-++ piece (quote-bytes rest))
    (trans (cong₂ _+_ (piece-nonempty (escaped? byte) byte) (quote-length rest))
      (cong suc
        (trans (sym (+-assoc w (length rest) (widening rest)))
          (trans (cong (_+ widening rest) (+-comm w (length rest)))
            (+-assoc (length rest) w (widening rest))))))
  where
  piece = if escaped? byte then escape byte else (byte ∷ [])
  w = pred (length piece)
  cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} →
    x ≡ y → u ≡ v → f x u ≡ f y v
  cong₂ f refl refl = refl

-- So the remaining input is fuel enough for the quoted bytes.
row-fuel : ∀ bytes rest →
  length (quote-bytes bytes ++ (34 ∷ rest)) ≡
    length bytes + suc (widening bytes + length rest)
row-fuel bytes rest =
  trans (length-++ (quote-bytes bytes) (34 ∷ rest))
    (trans (cong (_+ suc (length rest)) (quote-length bytes))
      (trans (+-assoc (length bytes) (widening bytes) (suc (length rest)))
        (cong (length bytes +_) (+-suc (widening bytes) (length rest)))))

read-quoted : ∀ bytes rest → Octets bytes →
  read-body (length (quote-bytes bytes ++ (34 ∷ rest)))
    (quote-bytes bytes ++ (34 ∷ rest)) ≡ just (bytes , rest)
read-quoted bytes rest octets =
  trans (cong (λ fuel → read-body fuel (quote-bytes bytes ++ (34 ∷ rest)))
          (row-fuel bytes rest))
    (quote-reads-back bytes rest (widening bytes + length rest) octets)
