{-# OPTIONS --safe --without-K #-}

module json where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The codec reads and writes nested values under a nesting limit. The value
-- model here is the part of JSON that nests: scalars and arrays. Text is a
-- list of tokens: a scalar, an opening bracket, or a closing bracket.

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

data Value : Set where
  scalar : ℕ → Value
  array : List Value → Value

data Token : Set where
  lit : ℕ → Token
  ⟦ ⟧ : Token

------------------------------------------------------------------------
-- Rendering

-- emit v k writes v in front of the output k that follows it, as the
-- renderer appends to one buffer.
mutual
  emit : Value → List Token → List Token
  emit (scalar n) k = lit n ∷ k
  emit (array vs) k = ⟦ ∷ emits vs (⟧ ∷ k)

  emits : List Value → List Token → List Token
  emits [] k = k
  emits (v ∷ vs) k = emit v (emits vs k)

render : Value → List Token
render v = emit v []

------------------------------------------------------------------------
-- Parsing

-- The parser collects the elements of an array in reverse and reverses them
-- when the array closes.
infixl 5 _ʳ++_

_ʳ++_ : List Value → List Value → List Value
[] ʳ++ ys = ys
(x ∷ xs) ʳ++ ys = xs ʳ++ (x ∷ ys)

reverse : List Value → List Value
reverse xs = xs ʳ++ []

reverse-ʳ++ : ∀ xs ys → reverse (xs ʳ++ ys) ≡ ys ʳ++ xs
reverse-ʳ++ [] ys = refl
reverse-ʳ++ (x ∷ xs) ys = reverse-ʳ++ xs (x ∷ ys)

-- At the end of input exactly one value must be left, outside every array.
finish : (outer : List (List Value)) (acc : List Value) → Maybe Value
finish [] [] = nothing
finish [] (v ∷ []) = just v
finish [] (v ∷ w ∷ acc) = nothing
finish (frame ∷ outer) acc = nothing

-- run ts d outer acc reads ts with d levels of nesting left. acc holds the
-- values of the innermost open array, outer those of the arrays around it.
-- Every value costs one level while it is read, whether or not it is an
-- array, so nesting deeper than the limit is refused instead of followed.
run : List Token → (d : ℕ) (outer : List (List Value)) (acc : List Value) →
  Maybe Value
run [] d outer acc = finish outer acc
run (lit n ∷ ts) zero outer acc = nothing
run (lit n ∷ ts) (suc d) outer acc = run ts (suc d) outer (scalar n ∷ acc)
run (⟦ ∷ ts) zero outer acc = nothing
run (⟦ ∷ ts) (suc d) outer acc = run ts d (acc ∷ outer) []
run (⟧ ∷ ts) d [] acc = nothing
run (⟧ ∷ ts) d (frame ∷ outer) acc =
  run ts (suc d) outer (array (reverse acc) ∷ frame)

-- The root value is at depth 0, so a limit of max leaves suc max levels.
parse : (max-depth : ℕ) → List Token → Maybe Value
parse max ts = run ts (suc max) [] []

------------------------------------------------------------------------
-- Nesting

infix 4 _⊢_ _⊢*_

-- d ⊢ v: the value v can be read with d levels left. suc max ⊢ v says that
-- no value inside v, v included, sits deeper than max.
mutual
  data _⊢_ : ℕ → Value → Set where
    scalar⊢ : ∀ {d n} → suc d ⊢ scalar n
    array⊢ : ∀ {d vs} → d ⊢* vs → suc d ⊢ array vs

  data _⊢*_ : ℕ → List Value → Set where
    []⊢ : ∀ {d} → d ⊢* []
    _∷⊢_ : ∀ {d v vs} → d ⊢ v → d ⊢* vs → d ⊢* (v ∷ vs)

-- Reading a rendered value that fits pushes exactly that value and leaves
-- the parser where it was. An array rebuilds its elements in order because
-- reversing the reversed accumulator gives them back.
mutual
  run-emit : ∀ {d v} k outer acc → d ⊢ v →
    run (emit v k) d outer acc ≡ run k d outer (v ∷ acc)
  run-emit k outer acc scalar⊢ = refl
  run-emit {suc d} {array vs} k outer acc (array⊢ fits) =
    trans (run-emits (⟧ ∷ k) (acc ∷ outer) [] fits)
      (cong (λ xs → run k (suc d) outer (array xs ∷ acc)) (reverse-ʳ++ vs []))

  run-emits : ∀ {d vs} k outer acc → d ⊢* vs →
    run (emits vs k) d outer acc ≡ run k d outer (vs ʳ++ acc)
  run-emits k outer acc []⊢ = refl
  run-emits {vs = v ∷ vs} k outer acc (fit ∷⊢ fits) =
    trans (run-emit (emits vs k) outer acc fit)
      (run-emits k outer (v ∷ acc) fits)

-- Rendering and then parsing returns the value, whenever the value nests no
-- deeper than the parser's limit.
parse-render : ∀ {max v} → suc max ⊢ v → parse max (render v) ≡ just v
parse-render fit = run-emit [] [] [] fit

just-injective : ∀ {v w : Value} → just v ≡ just w → v ≡ w
just-injective refl = refl

-- So two values within the limit that render alike are the same value.
render-injective : ∀ {max v w} → suc max ⊢ v → suc max ⊢ w →
  render v ≡ render w → v ≡ w
render-injective {max} fit-v fit-w same = just-injective
  (trans (sym (parse-render fit-v))
    (trans (cong (parse max) same) (parse-render fit-w)))

------------------------------------------------------------------------
-- The limit holds for every input

-- With no level left, no value is read at all.
exhausted : ∀ v k outer acc → run (emit v k) zero outer acc ≡ nothing
exhausted (scalar n) k outer acc = refl
exhausted (array vs) k outer acc = refl

ʳ++-⊢* : ∀ {d xs ys} → d ⊢* xs → d ⊢* ys → d ⊢* (xs ʳ++ ys)
ʳ++-⊢* []⊢ ys = ys
ʳ++-⊢* (x ∷⊢ xs) ys = ʳ++-⊢* xs (x ∷⊢ ys)

-- The arrays around the innermost one: each was opened one level higher.
data Open : ℕ → List (List Value) → Set where
  root : ∀ {d} → Open d []
  under : ∀ {d frame outer} → suc d ⊢* frame → Open (suc d) outer →
    Open d (frame ∷ outer)

-- The limit the whole parse started with: one more level per open array.
limit : ℕ → List (List Value) → ℕ
limit d [] = d
limit d (frame ∷ outer) = limit (suc d) outer

-- Whatever the parser accepts fits the limit it started with. This is about
-- arbitrary token lists, not only rendered values.
run-bounded : ∀ ts d outer acc {v} → Open d outer → d ⊢* acc →
  run ts d outer acc ≡ just v → limit d outer ⊢ v
run-bounded [] d [] (v ∷ []) root (fit ∷⊢ []⊢) refl = fit
run-bounded (lit n ∷ ts) (suc d) outer acc around fits p =
  run-bounded ts (suc d) outer (scalar n ∷ acc) around (scalar⊢ ∷⊢ fits) p
run-bounded (⟦ ∷ ts) (suc d) outer acc around fits p =
  run-bounded ts d (acc ∷ outer) [] (under fits around) []⊢ p
run-bounded (⟧ ∷ ts) d (frame ∷ outer) acc (under frame-fits around) fits p =
  run-bounded ts (suc d) outer (array (reverse acc) ∷ frame) around
    (array⊢ (ʳ++-⊢* fits []⊢) ∷⊢ frame-fits) p

parse-bounded : ∀ max ts {v} → parse max ts ≡ just v → suc max ⊢ v
parse-bounded max ts p = run-bounded ts (suc max) [] [] root []⊢ p

-- This proves a round trip and a nesting bound for a token-level model of
-- scalars and arrays. It does not model bytes, whitespace, separators,
-- string escapes, UTF-8, number lexemes, objects, the renderer's own limit,
-- or the node and byte budgets, and it does not show that the OxCaml codec
-- implements this machine or the RFC 8259 grammar. It is not a refinement
-- proof.

------------------------------------------------------------------------
-- Surrogate pairs in string escapes

-- `escaped_scalar` reads `\uXXXX`. A high surrogate D800–DBFF must be
-- followed by `\uXXXX` with a low surrogate DC00–DFFF, and the pair
-- becomes 0x10000 + ((high - 0xd800) lsl 10) + low - 0xdc00. The model
-- takes the offsets of the two units within their ranges, high and low
-- below 1024, and proves that the pair value is below 2^20, so the scalar
-- lies in U+10000–U+10FFFF, and that distinct pairs give distinct scalars.
-- It does not model hex digit parsing or the error paths.

open import Agda.Builtin.Nat using (_+_; _*_)

infix 4 _≤_ _<_
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

data ⊥ : Set where

infixr 4 _,_
data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n below = z≤n
≤-trans (s≤s below) (s≤s above) = s≤s (≤-trans below above)

+-monoʳ : ∀ k {m n} → m ≤ n → k + m ≤ k + n
+-monoʳ zero below = below
+-monoʳ (suc k) below = s≤s (+-monoʳ k below)

+-zero : ∀ m → m + zero ≡ m
+-zero zero = refl
+-zero (suc m) = cong suc (+-zero m)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
≡-≤ {m} refl = ≤-refl m

+-monoˡ : ∀ k {m n} → m ≤ n → m + k ≤ n + k
+-monoˡ k {m} {n} below =
  ≤-trans (≡-≤ (+-comm m k)) (≤-trans (+-monoʳ k below) (≡-≤ (+-comm k n)))

*-mono : ∀ k {m n} → m ≤ n → m * k ≤ n * k
*-mono k z≤n = z≤n
*-mono k (s≤s below) = +-monoʳ k (*-mono k below)

-- The offset of the pair within the supplementary planes, for base
-- k = 1024 = 2^10.
pair : ℕ → ℕ → ℕ → ℕ
pair k high low = low + high * k

-- With both offsets below k the pair is below k * k = 2^20, so
-- 0x10000 + pair ≤ 0x10FFFF. Stated for every base so that no large
-- literal is unfolded.
pair-bounded : ∀ k {high low} → high < k → low < k → pair k high low < k * k
pair-bounded (suc k) {high} {low} (s≤s high-max) (s≤s low-max) =
  s≤s (≤-trans (+-monoˡ (high * suc k) low-max)
    (+-monoʳ k (*-mono (suc k) high-max)))

≤-irrefl : ∀ {n} → suc n ≤ n → ⊥
≤-irrefl (s≤s inner) = ≤-irrefl inner

≤-+ʳ : ∀ m n → m ≤ m + n
≤-+ʳ zero n = z≤n
≤-+ʳ (suc m) n = s≤s (≤-+ʳ m n)

-- The supplementary result 0x10000 + pair never equals a unit decoded
-- alone, which is below 0x10000.
pair-supplementary : ∀ base {unit} p → unit < base → (base + p ≡ unit → ⊥)
pair-supplementary base {unit} p below equal =
  ≤-irrefl (≤-trans below (≤-trans (≤-+ʳ base p) (≡-≤ equal)))

-- Unique base-k decomposition: distinct pairs give distinct scalars.
+-cancel : ∀ k {a b} → k + a ≡ k + b → a ≡ b
+-cancel zero equal = equal
+-cancel (suc k) equal = +-cancel k (suc-injective equal)
  where
  suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-injective refl = refl

interchange : ∀ d k m → d + (k + m) ≡ k + (d + m)
interchange zero k m = refl
interchange (suc d) k m =
  trans (cong suc (interchange d k m)) (sym (+-suc k (d + m)))

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

below-base : ∀ {a k} m → a < k → a ≡ k + m → ⊥
below-base {a} {k} m below equal =
  ≤-irrefl (≤-trans below (≤-trans (≤-+ʳ k m) (≡-≤ (sym equal))))

pair-injective : ∀ k {high low high′ low′} → low < k → low′ < k →
  pair k high low ≡ pair k high′ low′ → (high ≡ high′) × (low ≡ low′)
pair-injective k {zero} {low} {zero} {low′} below below′ equal =
  refl , trans (sym (+-zero low)) (trans equal (+-zero low′))
pair-injective k {zero} {low} {suc high′} {low′} below below′ equal =
  ⊥-elim (below-base (low′ + high′ * k) below
    (trans (sym (+-zero low)) (trans equal (interchange low′ k (high′ * k)))))
pair-injective k {suc high} {low} {zero} {low′} below below′ equal =
  ⊥-elim (below-base (low + high * k) below′
    (trans (sym (+-zero low′)) (trans (sym equal) (interchange low k (high * k)))))
pair-injective k {suc high} {low} {suc high′} {low′} below below′ equal
  with pair-injective k {high} {low} {high′} {low′} below below′
         (+-cancel k (trans (sym (interchange low k (high * k)))
           (trans equal (interchange low′ k (high′ * k)))))
... | same-high , same-low = cong suc same-high , same-low

------------------------------------------------------------------------
-- String escapes written by the renderer read back exactly

-- `quoted` copies a byte unless it is `"`, `\`, or below 0x20. It writes
-- `\"`, `\\`, `\b`, `\f`, `\n`, `\r`, or `\t` where JSON has a short
-- escape and `\u00XX` with lowercase hex digits for the other control
-- bytes. The reader copies plain bytes, resolves escapes through
-- `escaped_scalar` and `hex_value`, and stops at the closing quote. Bytes
-- are numbers and `"` is 34, `\` is 92, and `u` is 117. OCaml's
-- `byte lsr 4` and `byte land 15` are modelled by Agda's builtin division
-- and remainder by 16; for bytes they agree. The model treats bytes at or
-- above 0x80 as plain bytes: the writer requires valid UTF-8 and the reader
-- checks it again, which this model does not cover. A `\uXXXX` escape is
-- read only when it denotes ASCII, the only kind the writer emits; surrogate
-- pairs are covered above. Byte and output budgets are not modelled. This
-- is a proof about the model, not a refinement proof of json.ml.

open import Agda.Builtin.Nat using (_==_; div-helper; mod-helper)
  renaming (_<_ to _<ᵇ_)
open import Agda.Builtin.Bool using (Bool; true; false)

infixr 0 if_then_else_

if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

-- The short escape letter `quoted` writes for a byte, if any.
letter : ℕ → Maybe ℕ
letter b =
  if b == 34 then just 34 else if b == 92 then just 92 else
  if b == 8 then just 98 else if b == 12 then just 102 else
  if b == 10 then just 110 else if b == 13 then just 114 else
  if b == 9 then just 116 else nothing

hex-digit : ℕ → ℕ
hex-digit d = if d <ᵇ 10 then 48 + d else 87 + d

-- `\u00XX` for a control byte, then the bytes that follow.
unicode-escape : ℕ → List ℕ → List ℕ
unicode-escape b k =
  92 ∷ 117 ∷ 48 ∷ 48 ∷ hex-digit (div-helper 0 15 b 15) ∷
  hex-digit (mod-helper 0 15 b 15) ∷ k

escape-with : Maybe ℕ → ℕ → List ℕ → List ℕ
escape-with (just c) b k = 92 ∷ c ∷ k
escape-with nothing b k = if b <ᵇ 32 then unicode-escape b k else b ∷ k

-- The bytes `quoted` writes for the body bs and its closing quote, in front
-- of the output k that follows them.
written : List ℕ → List ℕ → List ℕ
written [] k = 34 ∷ k
written (b ∷ bs) k = escape-with (letter b) b (written bs k)

-- The scalar `escaped_scalar` returns for a byte after a backslash.
unletter : ℕ → Maybe ℕ
unletter c =
  if c == 34 then just 34 else if c == 92 then just 92 else
  if c == 47 then just 47 else if c == 98 then just 8 else
  if c == 102 then just 12 else if c == 110 then just 10 else
  if c == 114 then just 13 else if c == 116 then just 9 else nothing

hex-value : ℕ → Maybe ℕ
hex-value c =
  if c <ᵇ 48 then nothing else if c <ᵇ 58 then just (c ∸ 48) else
  if c <ᵇ 65 then nothing else if c <ᵇ 71 then just (c ∸ 55) else
  if c <ᵇ 97 then nothing else if c <ᵇ 103 then just (c ∸ 87) else nothing
  where
  open import Agda.Builtin.Nat using () renaming (_-_ to _∸_)

Read : Set
Read = Maybe (List ℕ × List ℕ)

cons : ℕ → Read → Read
cons v (just (vs , rest)) = just (v ∷ vs , rest)
cons v nothing = nothing

ascii : Maybe ℕ → Maybe ℕ → Maybe ℕ → Maybe ℕ → Maybe ℕ
ascii (just a) (just b) (just c) (just d) =
  if v <ᵇ 128 then just v else nothing
  where
  v = d + 16 * (c + 16 * (b + 16 * a))
ascii _ _ _ _ = nothing

-- Reading a string body: the decoded bytes and the input after the quote.
mutual
  body : List ℕ → Read
  body [] = nothing
  body (b ∷ rest) = byte (b == 34) (b == 92) (b <ᵇ 32) b rest

  byte : (closing backslash low : Bool) → ℕ → List ℕ → Read
  byte true backslash low b rest = just ([] , rest)
  byte false true low b rest = escaped rest
  byte false false true b rest = nothing
  byte false false false b rest = cons b (body rest)

  escaped : List ℕ → Read
  escaped [] = nothing
  escaped (c ∷ rest) = after-backslash (c == 117) (unletter c) rest

  after-backslash : Bool → Maybe ℕ → List ℕ → Read
  after-backslash true found rest = unicode rest
  after-backslash false (just v) rest = cons v (body rest)
  after-backslash false nothing rest = nothing

  unicode : List ℕ → Read
  unicode (a ∷ b ∷ c ∷ d ∷ rest) =
    resolved (ascii (hex-value a) (hex-value b) (hex-value c) (hex-value d))
      rest
  unicode _ = nothing

  resolved : Maybe ℕ → List ℕ → Read
  resolved (just v) rest = cons v (body rest)
  resolved nothing rest = nothing

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero p = refl
==-sound (suc m) (suc n) p = cong suc (==-sound m n p)

-- Every control byte reads back from its `\u00XX` escape, checked byte by
-- byte. Bytes 16 to 31 are written as 16 + b because Agda expands literal
-- patterns only up to 20.
control-high : ∀ b k → (b <ᵇ 16) ≡ true →
  body (unicode-escape (16 + b) k) ≡ cons (16 + b) (body k)
control-high 0 k below = refl
control-high 1 k below = refl
control-high 2 k below = refl
control-high 3 k below = refl
control-high 4 k below = refl
control-high 5 k below = refl
control-high 6 k below = refl
control-high 7 k below = refl
control-high 8 k below = refl
control-high 9 k below = refl
control-high 10 k below = refl
control-high 11 k below = refl
control-high 12 k below = refl
control-high 13 k below = refl
control-high 14 k below = refl
control-high 15 k below = refl
control-high (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc b)))))))))))))))) k ()

control : ∀ b k → (b <ᵇ 32) ≡ true → body (unicode-escape b k) ≡ cons b (body k)
control 0 k below = refl
control 1 k below = refl
control 2 k below = refl
control 3 k below = refl
control 4 k below = refl
control 5 k below = refl
control 6 k below = refl
control 7 k below = refl
control 8 k below = refl
control 9 k below = refl
control 10 k below = refl
control 11 k below = refl
control 12 k below = refl
control 13 k below = refl
control 14 k below = refl
control 15 k below = refl
control (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc b)))))))))))))))) k below = control-high b k below

-- Each byte the renderer writes reads back as itself.
step : ∀ b k → body (escape-with (letter b) b k) ≡ cons b (body k)
step b k with b == 34 in e34
... | true rewrite ==-sound b 34 e34 = refl
... | false with b == 92 in e92
...   | true rewrite ==-sound b 92 e92 = refl
...   | false with b == 8 in e8
...     | true rewrite ==-sound b 8 e8 = refl
...     | false with b == 12 in e12
...       | true rewrite ==-sound b 12 e12 = refl
...       | false with b == 10 in e10
...         | true rewrite ==-sound b 10 e10 = refl
...         | false with b == 13 in e13
...           | true rewrite ==-sound b 13 e13 = refl
...           | false with b == 9 in e9
...             | true rewrite ==-sound b 9 e9 = refl
...             | false with b <ᵇ 32 in below
...               | true = control b k below
...               | false rewrite e34 | e92 | below = refl

-- Reading what the renderer wrote returns the body and stops right after
-- its closing quote.
body-written : ∀ bs k → body (written bs k) ≡ just (bs , k)
body-written [] k = refl
body-written (b ∷ bs) k =
  trans (step b (written bs k)) (cong (cons b) (body-written bs k))

-- So distinct bodies are written as distinct bytes.
written-injective : ∀ bs cs k → written bs k ≡ written cs k → bs ≡ cs
written-injective bs cs k same = first (just-injective′
  (trans (sym (body-written bs k))
    (trans (cong body same) (body-written cs k))))
  where
  just-injective′ : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
  just-injective′ refl = refl
  first : ∀ {x y r s : List ℕ} → (x , r) ≡ (y , s) → x ≡ y
  first refl = refl

------------------------------------------------------------------------
-- Member lookup

-- `object_member` runs `find_field` over the decoded fields in order. Every
-- field costs one unit of [max_fields] before its name is compared, so the
-- scan stops with Resource_exhausted at the first field past the budget.
-- A second field with the requested name raises Duplicate_member at once;
-- otherwise the scan continues to the end, so a later duplicate is never
-- hidden by an earlier match. Names are numbers here; `key <> name` is
-- `_==_`.
data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

module Members (A : Set) where

  data Lookup : Set where
    answer : Maybe A → Lookup
    duplicate-member : Lookup
    fields-exhausted : Lookup

  mutual
    find : ℕ → ℕ → Maybe A → List (ℕ × A) → Lookup
    find name r found [] = answer found
    find name zero found (entry ∷ fields) = fields-exhausted
    find name (suc r) found ((key , value) ∷ fields) =
      visit name r found value fields (key == name)

    visit : ℕ → ℕ → Maybe A → A → List (ℕ × A) → Bool → Lookup
    visit name r found value fields false = find name r found fields
    visit name r nothing value fields true = find name r (just value) fields
    visit name r (just earlier) value fields true = duplicate-member

  object-member : ℕ → List (ℕ × A) → ℕ → Lookup
  object-member max-fields fields name = find name max-fields nothing fields

  count : List (ℕ × A) → ℕ
  count [] = zero
  count (entry ∷ fields) = suc (count fields)

  -- The values of the fields with the requested name, in order.
  keep : Bool → A → List A → List A
  keep true value values = value ∷ values
  keep false value values = values

  occurrences : ℕ → List (ℕ × A) → List A
  occurrences name [] = []
  occurrences name ((key , value) ∷ fields) =
    keep (key == name) value (occurrences name fields)

  -- The documented answer: no field, the one value, or a duplicate.
  settle : Maybe A → List A → Lookup
  settle found [] = answer found
  settle nothing (value ∷ []) = answer (just value)
  settle nothing (value ∷ other ∷ values) = duplicate-member
  settle (just earlier) (value ∷ values) = duplicate-member

  -- Within the budget the lookup is exactly the documented answer.
  within : ∀ name r found fields → count fields ≤ r →
    find name r found fields ≡ settle found (occurrences name fields)
  within name r found [] le = refl
  within name (suc r) found ((key , value) ∷ fields) (s≤s le) =
    visit-step (key == name) found
    where
    visit-step : ∀ b found →
      visit name r found value fields b ≡
      settle found (keep b value (occurrences name fields))
    visit-step false found = within name r found fields le
    visit-step true nothing = trans (within name r (just value) fields le)
      (shift (occurrences name fields))
      where
      shift : ∀ values →
        settle (just value) values ≡ settle nothing (value ∷ values)
      shift [] = refl
      shift (other ∷ values) = refl
    visit-step true (just earlier) = refl

  member-within : ∀ max-fields fields name → count fields ≤ max-fields →
    object-member max-fields fields name ≡
    settle nothing (occurrences name fields)
  member-within max-fields fields name = within name max-fields nothing fields

  -- So a name that occurs twice is refused, never resolved to either value.
  duplicate-refused : ∀ max-fields fields name {value other values} →
    count fields ≤ max-fields →
    occurrences name fields ≡ value ∷ other ∷ values →
    object-member max-fields fields name ≡ duplicate-member
  duplicate-refused max-fields fields name le eq =
    trans (member-within max-fields fields name le)
      (cong (settle nothing) eq)

  -- Past the budget the lookup never answers: it is exhausted, or it has
  -- already met a duplicate within the budget.
  data Refused : Lookup → Set where
    by-budget : Refused fields-exhausted
    by-duplicate : Refused duplicate-member

  beyond : ∀ name r found fields → r < count fields →
    Refused (find name r found fields)
  beyond name zero found (entry ∷ fields) lt = by-budget
  beyond name (suc r) found ((key , value) ∷ fields) (s≤s lt) =
    visit-step (key == name) found
    where
    visit-step : ∀ b found → Refused (visit name r found value fields b)
    visit-step false found = beyond name r found fields lt
    visit-step true nothing = beyond name r (just value) fields lt
    visit-step true (just earlier) = by-duplicate

  compare : ∀ m n → (m ≤ n) ⊎ (n < m)
  compare zero n = inj₁ z≤n
  compare (suc m) zero = inj₂ (s≤s z≤n)
  compare (suc m) (suc n) = lift (compare m n)
    where
    lift : (m ≤ n) ⊎ (n < m) → (suc m ≤ suc n) ⊎ (suc n < suc m)
    lift (inj₁ p) = inj₁ (s≤s p)
    lift (inj₂ q) = inj₂ (s≤s q)

  answer-within : ∀ max-fields fields name {m} →
    object-member max-fields fields name ≡ answer m →
    count fields ≤ max-fields
  answer-within max-fields fields name {m} eq =
    resolve (compare (count fields) max-fields)
    where
    refused-answer : ∀ {l} → Refused l → l ≡ answer m → ⊥
    refused-answer by-budget ()
    refused-answer by-duplicate ()
    resolve : (count fields ≤ max-fields) ⊎ (max-fields < count fields) →
      count fields ≤ max-fields
    resolve (inj₁ le) = le
    resolve (inj₂ lt) =
      ⊥-elim (refused-answer (beyond name max-fields nothing fields lt) eq)

-- The cases of json_test.ml: three fields fit a budget of three, a fourth
-- exhausts it, and a value without members has none.
module Example = Members ℕ

three-fields : Example.object-member 3 ((0 , 10) ∷ (1 , 11) ∷ (2 , 12) ∷ []) 2
  ≡ Example.answer (just 12)
three-fields = refl

four-fields :
  Example.object-member 3 ((0 , 10) ∷ (1 , 11) ∷ (2 , 12) ∷ (3 , 13) ∷ []) 9
  ≡ Example.fields-exhausted
four-fields = refl

no-fields : Example.object-member 0 [] 5 ≡ Example.answer nothing
no-fields = refl

------------------------------------------------------------------------
-- Integer lexemes

-- `integer` reads a Number whose lexeme has at most 20 bytes and contains
-- no '.', 'e' or 'E' with int_of_string_opt, and refuses every other
-- lexeme. The parser admits only RFC 8259 lexemes: an optional minus sign,
-- the digit 0 or digits without a leading zero, then an optional fraction
-- and exponent. The model reads a lexeme through its sign and digits. It
-- takes int_of_string_opt as exact decimal reading with a check against the
-- 63-bit range [min_int, max_int]; it does not model the standard library.
module Integers where

  open import Agda.Builtin.Nat using () renaming (_<_ to _<ᵇ_)

  data Digits : Set where
    zero-digit : Digits
    -- A leading digit suc d, which is not 0, and the digits after it.
    leading : ℕ → List ℕ → Digits

  data Lexeme : Set where
    integral : (negative : Bool) → Digits → Lexeme
    -- A lexeme with a fraction or an exponent, whatever its value.
    fractional : Lexeme

  digits-length : List ℕ → ℕ
  digits-length [] = zero
  digits-length (d ∷ ds) = suc (digits-length ds)

  horner : ℕ → List ℕ → ℕ
  horner acc [] = acc
  horner acc (d ∷ ds) = horner (acc * 10 + d) ds

  magnitude : Digits → ℕ
  magnitude zero-digit = 0
  magnitude (leading d ds) = horner (suc d) ds

  digit-count : Digits → ℕ
  digit-count zero-digit = 1
  digit-count (leading d ds) = suc (digits-length ds)

  sign-bytes : Bool → ℕ
  sign-bytes true = 1
  sign-bytes false = 0

  not : Bool → Bool
  not true = false
  not false = true

  max-int : ℕ
  max-int = 4611686018427387903

  -- int_of_string_opt accepts a magnitude up to max_int, or up to
  -- max_int + 1 after a minus sign.
  in-range : Bool → ℕ → Bool
  in-range false m = not (max-int <ᵇ m)
  in-range true m = not (suc max-int <ᵇ m)

  integer : Lexeme → Maybe (Bool × ℕ)
  integer fractional = nothing
  integer (integral negative ds) =
    if 20 <ᵇ (sign-bytes negative + digit-count ds) then nothing
    else (if in-range negative (magnitude ds)
          then just (negative , magnitude ds) else nothing)

  -- No rounding: a fraction or an exponent is refused even when the value
  -- is an integer.
  fraction-refused : integer fractional ≡ nothing
  fraction-refused = refl

  data _⊎′_ (A B : Set) : Set where
    left : A → A ⊎′ B
    right : B → A ⊎′ B

  -- Bool comparisons against the order.
  not-true : ∀ {b} → not b ≡ true → b ≡ false
  not-true {false} p = refl

  <ᵇ-false : ∀ m n → (m <ᵇ n) ≡ false → n ≤ m
  <ᵇ-false m zero p = z≤n
  <ᵇ-false (suc m) (suc n) p = s≤s (<ᵇ-false m n p)

  ≤-<ᵇ : ∀ {m n} → n ≤ m → (m <ᵇ n) ≡ false
  ≤-<ᵇ {m} {zero} z≤n = refl
  ≤-<ᵇ (s≤s p) = ≤-<ᵇ p

  <ᵇ-true : ∀ m n → (m <ᵇ n) ≡ true → suc m ≤ n
  <ᵇ-true zero (suc n) p = s≤s z≤n
  <ᵇ-true (suc m) (suc n) p = s≤s (<ᵇ-true m n p)

  ≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
  ≤-step z≤n = z≤n
  ≤-step (s≤s p) = s≤s (≤-step p)

  -- A magnitude in range is at most max_int + 1.
  range-bound : ∀ negative m → in-range negative m ≡ true → m ≤ suc max-int
  range-bound false m p = ≤-step (<ᵇ-false max-int m (not-true p))
  range-bound true m p = <ᵇ-false (suc max-int) m (not-true p)

  -- Reading more digits multiplies by ten: k digits after an accumulator
  -- give at least acc · 10^k.
  shift : ℕ → ℕ → ℕ
  shift acc zero = acc
  shift acc (suc k) = shift (acc * 10) k

  shift-mono : ∀ {a b} k → a ≤ b → shift a k ≤ shift b k
  shift-mono zero le = le
  shift-mono (suc k) le = shift-mono k (*-mono 10 le)

  ≤-+ˡ : ∀ k m → m ≤ k + m
  ≤-+ˡ zero m = ≤-refl m
  ≤-+ˡ (suc k) m = ≤-step (≤-+ˡ k m)

  ≤-*10 : ∀ a → a ≤ a * 10
  ≤-*10 zero = z≤n
  ≤-*10 (suc a) = s≤s (≤-trans (≤-*10 a) (≤-+ˡ 9 (a * 10)))

  shift-more : ∀ a j k → shift a k ≤ shift a (j + k)
  shift-more a zero k = ≤-refl (shift a k)
  shift-more a (suc j) k =
    ≤-trans (shift-more a j k) (shift-mono (j + k) (≤-*10 a))

  horner-grows : ∀ acc ds → shift acc (digits-length ds) ≤ horner acc ds
  horner-grows acc [] = ≤-refl acc
  horner-grows acc (d ∷ ds) =
    ≤-trans (shift-mono (digits-length ds) (≤-+ʳ (acc * 10) d))
      (horner-grows (acc * 10 + d) ds)

  -- Twenty digits without a leading zero are at least 10^19, which is past
  -- max_int + 1 = 2^62.
  ten-to-19 : shift 1 19 ≡ 10000000000000000000
  ten-to-19 = refl

  past-range : suc (suc max-int) ≤ shift 1 19
  past-range = <ᵇ-true (suc max-int) (shift 1 19) refl

  -- n is m plus a gap.
  data Gap (n m : ℕ) : Set where
    gap : (k : ℕ) → n ≡ k + m → Gap n m

  split : ∀ {m n} → m ≤ n → Gap n m
  split {zero} {n} z≤n = gap n (sym (+-zero n))
  split {suc m} {suc n} (s≤s le) = widen (split le)
    where
    widen : Gap n m → Gap (suc n) (suc m)
    widen (gap k eq) = gap k (trans (cong suc eq) (sym (+-suc k m)))

  compare′ : ∀ m n → (m ≤ n) ⊎′ (n < m)
  compare′ zero n = left z≤n
  compare′ (suc m) zero = right (s≤s z≤n)
  compare′ (suc m) (suc n) = lift (compare′ m n)
    where
    lift : (m ≤ n) ⊎′ (n < m) → (suc m ≤ suc n) ⊎′ (suc n < suc m)
    lift (left p) = left (s≤s p)
    lift (right q) = right (s≤s q)

  -- So an in-range magnitude has at most 19 digits.
  short-digits : ∀ ds → magnitude ds ≤ suc max-int → digit-count ds ≤ 19
  short-digits zero-digit le = s≤s z≤n
  short-digits (leading d ds) le = count (compare′ (digits-length ds) 18)
    where
    long : Gap (digits-length ds) 19 → ⊥
    long (gap k eq) = ≤-irrefl
      (≤-trans past-range
        (≤-trans (shift-more 1 k 19)
          (≤-trans (≡-≤ (cong (shift 1) (sym eq)))
            (≤-trans (shift-mono (digits-length ds) (s≤s z≤n))
              (≤-trans (horner-grows (suc d) ds) le)))))
    count : (digits-length ds ≤ 18) ⊎′ (18 < digits-length ds) →
      digit-count (leading d ds) ≤ 19
    count (left few) = s≤s few
    count (right many) = ⊥-elim (long (split many))

  -- The 20-byte guard never refuses an in-range integer, so `integer` is
  -- exactly int_of_string_opt on every integral lexeme: the exact value
  -- in range, and nothing outside it.
  short-lexeme : ∀ negative ds → in-range negative (magnitude ds) ≡ true →
    sign-bytes negative + digit-count ds ≤ 20
  short-lexeme false ds p = ≤-step (short-digits ds (range-bound false _ p))
  short-lexeme true ds p = s≤s (short-digits ds (range-bound true _ p))

  integer-in-range : ∀ negative ds → in-range negative (magnitude ds) ≡ true →
    integer (integral negative ds) ≡ just (negative , magnitude ds)
  integer-in-range negative ds p
    rewrite ≤-<ᵇ (short-lexeme negative ds p) | p = refl

  integer-out-of-range : ∀ negative ds →
    in-range negative (magnitude ds) ≡ false →
    integer (integral negative ds) ≡ nothing
  integer-out-of-range negative ds p
    with 20 <ᵇ (sign-bytes negative + digit-count ds)
  ... | true = refl
  ... | false rewrite p = refl

  -- max_int and min_int themselves are read back.
  max-int-read : integer (integral false (leading 3 (6 ∷ 1 ∷ 1 ∷ 6 ∷ 8 ∷ 6 ∷
    0 ∷ 1 ∷ 8 ∷ 4 ∷ 2 ∷ 7 ∷ 3 ∷ 8 ∷ 7 ∷ 9 ∷ 0 ∷ 3 ∷ [])))
    ≡ just (false , max-int)
  max-int-read = refl

  min-int-read : integer (integral true (leading 3 (6 ∷ 1 ∷ 1 ∷ 6 ∷ 8 ∷ 6 ∷
    0 ∷ 1 ∷ 8 ∷ 4 ∷ 2 ∷ 7 ∷ 3 ∷ 8 ∷ 7 ∷ 9 ∷ 0 ∷ 4 ∷ [])))
    ≡ just (true , suc max-int)
  min-int-read = refl

  past-max-refused : integer (integral false (leading 3 (6 ∷ 1 ∷ 1 ∷ 6 ∷ 8 ∷
    6 ∷ 0 ∷ 1 ∷ 8 ∷ 4 ∷ 2 ∷ 7 ∷ 3 ∷ 8 ∷ 7 ∷ 9 ∷ 0 ∷ 4 ∷ [])))
    ≡ nothing
  past-max-refused = refl
