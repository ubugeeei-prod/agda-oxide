{-# OPTIONS --safe --without-K #-}

module tokens where

open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The lexer stores token starts and the final offset. The differences
-- between consecutive boundaries must account for every source byte,
-- whatever the bytes are.

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-injective refl = refl

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

infix 4 _≤_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

m≤n⇒m≤1+n : ∀ {m n} → m ≤ n → m ≤ suc n
m≤n⇒m≤1+n z≤n = z≤n
m≤n⇒m≤1+n (s≤s p) = s≤s (m≤n⇒m≤1+n p)

minimum : ℕ → ℕ → ℕ
minimum zero n = zero
minimum (suc m) zero = zero
minimum (suc m) (suc n) = suc (minimum m n)

-- If the tokens fit the caller's budget and the byte count, they fit within
-- their minimum. The scanner proves the byte bound below for nonempty tokens.
fits-minimum : ∀ {count bytes budget} →
  count ≤ bytes → count ≤ budget → count ≤ minimum bytes budget
fits-minimum z≤n z≤n = z≤n
fits-minimum (s≤s bytes) (s≤s budget) = s≤s (fits-minimum bytes budget)

infixr 5 _++_

_++_ : List ℕ → List ℕ → List ℕ
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : List ℕ → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)

sum : List ℕ → ℕ
sum [] = zero
sum (n ∷ ns) = n + sum ns

concat : List (List ℕ) → List ℕ
concat [] = []
concat (xs ∷ xss) = xs ++ concat xss

take : ℕ → List ℕ → List ℕ
take zero xs = []
take (suc n) [] = []
take (suc n) (x ∷ xs) = x ∷ take n xs

drop : ∀ {A : Set} → ℕ → List A → List A
drop zero xs = xs
drop (suc n) [] = []
drop (suc n) (x ∷ xs) = drop n xs

take-++-drop : ∀ n xs → take n xs ++ drop n xs ≡ xs
take-++-drop zero xs = refl
take-++-drop (suc n) [] = refl
take-++-drop (suc n) (x ∷ xs) = cong (λ r → x ∷ r) (take-++-drop n xs)

-- The instance delimiters classify a complete word by its UTF-8 bytes.
data InstanceDelimiter : Set where
  opening closing : InstanceDelimiter

instance-delimiter : List ℕ → Maybe InstanceDelimiter
instance-delimiter (a ∷ b ∷ c ∷ []) =
  classify (a == 226) (b == 166) (c == 131) (c == 132)
  where
    classify : Bool → Bool → Bool → Bool → Maybe InstanceDelimiter
    classify true true true _ = just opening
    classify true true false true = just closing
    classify _ _ _ _ = nothing
instance-delimiter _ = nothing

opening-bytes : instance-delimiter (226 ∷ 166 ∷ 131 ∷ []) ≡ just opening
opening-bytes = refl

closing-bytes : instance-delimiter (226 ∷ 166 ∷ 132 ∷ []) ≡ just closing
closing-bytes = refl

opening-inside-word : ∀ b rest →
  instance-delimiter (226 ∷ 166 ∷ 131 ∷ b ∷ rest) ≡ nothing
opening-inside-word b rest = refl

closing-inside-word : ∀ b rest →
  instance-delimiter (226 ∷ 166 ∷ 132 ∷ b ∷ rest) ≡ nothing
closing-inside-word b rest = refl

-- Lengths that are all positive.
data Positive : List ℕ → Set where
  []⁺ : Positive []
  suc∷ : ∀ {n ns} → Positive ns → Positive (suc n ∷ ns)

------------------------------------------------------------------------
-- Scanning

-- A scanning rule keeps a state while it is inside a token. begin b is the
-- state after a token's first byte b; extend s b is the state after one
-- more byte, or nothing when b does not belong to the token. A comment
-- depth or a pending escape is such a state. The laws hold for every rule.
module Scan {S : Set} (begin : ℕ → S) (extend : S → ℕ → Maybe S) where

  -- run s n bs: the current token already holds suc n bytes.
  run : S → ℕ → List ℕ → List ℕ
  run s n [] = suc n ∷ []
  run s n (b ∷ bs) with extend s b
  ... | just s′ = run s′ (suc n) bs
  ... | nothing = suc n ∷ run (begin b) zero bs

  -- The token lengths of a source, in order.
  lex : List ℕ → List ℕ
  lex [] = []
  lex (b ∷ bs) = run (begin b) zero bs

  -- Token lengths sum to the source length: the end of the last token is
  -- the end of the source, where the virtual end token sits.
  sum-run : ∀ s n bs → sum (run s n bs) ≡ suc n + length bs
  sum-run s n [] = refl
  sum-run s n (b ∷ bs) with extend s b
  ... | just s′ =
    trans (sum-run s′ (suc n) bs) (sym (+-suc (suc n) (length bs)))
  ... | nothing = cong (λ k → suc n + k) (sum-run (begin b) zero bs)

  sum-lex : ∀ bs → sum (lex bs) ≡ length bs
  sum-lex [] = refl
  sum-lex (b ∷ bs) = sum-run (begin b) zero bs

  -- Every token is non-empty: each step of the scanner makes progress …
  positive-run : ∀ s n bs → Positive (run s n bs)
  positive-run s n [] = suc∷ []⁺
  positive-run s n (b ∷ bs) with extend s b
  ... | just s′ = positive-run s′ (suc n) bs
  ... | nothing = suc∷ (positive-run (begin b) zero bs)

  positive-lex : ∀ bs → Positive (lex bs)
  positive-lex [] = []⁺
  positive-lex (b ∷ bs) = positive-run (begin b) zero bs

  -- … so there are never more tokens than bytes.
  length-run : ∀ s n bs → length (run s n bs) ≤ suc (length bs)
  length-run s n [] = s≤s z≤n
  length-run s n (b ∷ bs) with extend s b
  ... | just s′ = m≤n⇒m≤1+n (length-run s′ (suc n) bs)
  ... | nothing = s≤s (length-run (begin b) zero bs)

  length-lex : ∀ bs → length (lex bs) ≤ length bs
  length-lex [] = z≤n
  length-lex (b ∷ bs) = length-run (begin b) zero bs

------------------------------------------------------------------------
-- Spellings

-- Cut a source into consecutive pieces of the given lengths. Each piece is
-- the slice a token's start and length select.
spellings : List ℕ → List ℕ → List (List ℕ)
spellings [] bs = []
spellings (n ∷ ns) bs = take n bs ∷ spellings ns (drop n bs)

drop-length : ∀ n bs {m} → n + m ≡ length bs → m ≡ length (drop n bs)
drop-length zero bs p = p
drop-length (suc n) (b ∷ bs) p = drop-length n bs (suc-injective p)

-- Lengths that sum to the source length cut it without loss: the pieces,
-- concatenated, are the source.
concat-spellings : ∀ ns bs → sum ns ≡ length bs →
  concat (spellings ns bs) ≡ bs
concat-spellings [] [] p = refl
concat-spellings (n ∷ ns) bs p =
  trans
    (cong (λ r → take n bs ++ r)
      (concat-spellings ns (drop n bs) (drop-length n bs p)))
    (take-++-drop n bs)

-- So lexing is lossless for every rule and every source, well-formed or
-- not: concatenating the token spellings reproduces the source.
lossless : ∀ {S : Set} (begin : ℕ → S) (extend : S → ℕ → Maybe S) bs →
  concat (spellings (Scan.lex begin extend bs) bs) ≡ bs
lossless begin extend bs =
  concat-spellings (Scan.lex begin extend bs) bs (Scan.sum-lex begin extend bs)

-- A literate prefix can contain both prose and earlier code. Skip its
-- tokens in the spelling stream to recover exactly the final code region.
drop-sum : ∀ m n (bs : List ℕ) → drop n (drop m bs) ≡ drop (m + n) bs
drop-sum zero n bs = refl
drop-sum (suc m) zero [] = refl
drop-sum (suc m) (suc n) [] = refl
drop-sum (suc m) n (b ∷ bs) = drop-sum m n bs

remaining-spellings : ∀ ns ms bs →
  drop (length ns) (spellings (ns ++ ms) bs) ≡ spellings ms (drop (sum ns) bs)
remaining-spellings [] ms bs = refl
remaining-spellings (n ∷ ns) ms bs =
  trans (remaining-spellings ns ms (drop n bs))
    (cong (spellings ms) (drop-sum n (sum ns) bs))

final-code-lossless : ∀ {S : Set} (begin : ℕ → S) (extend : S → ℕ → Maybe S) ns (bs : List ℕ) →
  let body = drop (sum ns) bs in
  concat (drop (length ns) (spellings (ns ++ Scan.lex begin extend body) bs)) ≡ body
final-code-lossless begin extend ns bs =
  trans (cong concat (remaining-spellings ns (Scan.lex begin extend body) bs))
    (lossless begin extend body)
  where
    body = drop (sum ns) bs

------------------------------------------------------------------------
-- Recovery

-- A rule that extends nothing gives every byte a token of its own. This is
-- how a byte that fits no token is kept: it is emitted as it stands, never
-- dropped or replaced.
bytewise : List ℕ → List ℕ
bytewise = Scan.lex (λ b → b) (λ s b → nothing)

bytewise-ones : ∀ b bs → bytewise (b ∷ bs) ≡ 1 ∷ bytewise bs
bytewise-ones b [] = refl
bytewise-ones b (c ∷ bs) = refl

bytewise-lossless : ∀ bs → concat (spellings (bytewise bs) bs) ≡ bs
bytewise-lossless = lossless (λ b → b) (λ s b → nothing)

-- This model decides byte by byte from a state. The position-level model
-- below admits lookahead and UTF-8 widths. Neither models token kinds,
-- keywords, line and column positions, diagnostics, or the token storage
-- and budgets of the scanner, and neither shows that the OxCaml lexer
-- follows such a rule. It is not a refinement proof.

------------------------------------------------------------------------
-- The cursor can count significant tokens from their kind flags. This count
-- is the size of the parser's projection, for every trivia classification.
-- A true flag marks a significant token.

significant : List Bool → ℕ
significant [] = zero
significant (false ∷ flags) = significant flags
significant (true ∷ flags) = suc (significant flags)

indices : ℕ → List Bool → List ℕ
indices start [] = []
indices start (false ∷ flags) = indices (suc start) flags
indices start (true ∷ flags) = start ∷ indices (suc start) flags

significant-size : ∀ start flags →
  length (indices start flags) ≡ significant flags
significant-size start [] = refl
significant-size start (false ∷ flags) = significant-size (suc start) flags
significant-size start (true ∷ flags) =
  cong suc (significant-size (suc start) flags)

------------------------------------------------------------------------
-- A word of plain bytes advances both the source position and the column.

plain-run : (ℕ → Bool) → List ℕ → ℕ
plain-run plain [] = zero
plain-run plain (byte ∷ bytes) with plain byte
... | true = suc (plain-run plain bytes)
... | false = zero

data AllPlain (plain : ℕ → Bool) : List ℕ → Set where
  empty-plain : AllPlain plain []
  cons-plain : ∀ {byte bytes} →
    plain byte ≡ true → AllPlain plain bytes → AllPlain plain (byte ∷ bytes)

skip-plain-prefix : ∀ plain {prefix} suffix → AllPlain plain prefix →
  plain-run plain (prefix ++ suffix) ≡ length prefix + plain-run plain suffix
skip-plain-prefix plain suffix empty-plain = refl
skip-plain-prefix plain suffix (cons-plain yes rest) rewrite yes =
  cong suc (skip-plain-prefix plain suffix rest)

------------------------------------------------------------------------
-- The scan loop over positions

-- `scan` runs `while not (at_end tokens) do scan_one tokens`. `scan_one`
-- records `start = tokens.position`, moves the position past one token, and
-- `emit` stores `start`. The next start or the final offset closes the
-- range between two consecutive positions of the loop. Every branch
-- moves by at least one byte and stays within the source. A space or word
-- run includes its first byte. `advance` moves by the width
-- `Utf8.decode` reports, one for a malformed byte, or by two for CRLF only
-- when the LF is present. A BOM is taken only after `starts_with` sees its
-- three bytes, and comments and literals stop at the end. The model takes
-- any width function with these two properties, so lookahead and UTF-8
-- decoding are allowed; it does not model the branches themselves.

open import Agda.Builtin.Nat using () renaming (_<_ to _<ᵇ_; _-_ to _∸_)

record Span : Set where
  constructor span
  field
    start width : ℕ

open Span using (start; width)

-- Tiles p q ts: the spans ts cover p .. q in order, each nonempty, each
-- starting where the one before it ended.
data Tiles : ℕ → ℕ → List Span → Set where
  done : ∀ {p} → Tiles p p []
  next : ∀ {p q w ts} → 1 ≤ w → Tiles (p + w) q ts → Tiles p q (span p w ∷ ts)

-- Recover all spans from their starts and one final boundary.
span-starts : List Span → List ℕ
span-starts [] = []
span-starts (s ∷ ss) = start s ∷ span-starts ss

first-or : ℕ → List ℕ → ℕ
first-or q [] = q
first-or q (p ∷ ps) = p

read-spans : ℕ → List ℕ → List Span
read-spans q [] = []
read-spans q (p ∷ ps) = span p (first-or q ps ∸ p) ∷ read-spans q ps

first-start : ∀ {p q ts} → Tiles p q ts → first-or q (span-starts ts) ≡ p
first-start done = refl
first-start (next _ _) = refl

recover-width : ∀ p w → (p + w) ∸ p ≡ w
recover-width zero w = refl
recover-width (suc p) w = recover-width p w

read-span-starts : ∀ {p q ts} → Tiles p q ts → read-spans q (span-starts ts) ≡ ts
read-span-starts done = refl
read-span-starts {p} (next {w = w} _ rest)
  rewrite first-start rest | recover-width p w | read-span-starts rest = refl

infixr 5 _++ˢ_

_++ˢ_ : List Span → List Span → List Span
[] ++ˢ ys = ys
(x ∷ xs) ++ˢ ys = x ∷ (xs ++ˢ ys)

-- Consecutive tilings compose.
tiles-++ : ∀ {p q r ts us} → Tiles p q ts → Tiles q r us → Tiles p r (ts ++ˢ us)
tiles-++ done u = u
tiles-++ (next w t) u = next w (tiles-++ t u)

widths : List Span → List ℕ
widths [] = []
widths (s ∷ ss) = width s ∷ widths ss

+-assoc : ∀ l m n → (l + m) + n ≡ l + (m + n)
+-assoc zero m n = refl
+-assoc (suc l) m n = cong suc (+-assoc l m n)

-- A tiling from p to q has widths summing to the distance.
tiles-sum : ∀ {p q ts} → Tiles p q ts → p + sum (widths ts) ≡ q
tiles-sum {p} done = +-zero p
  where
  +-zero : ∀ m → m + zero ≡ m
  +-zero zero = refl
  +-zero (suc m) = cong suc (+-zero m)
tiles-sum {p} (next {w = w} {ts = ts} pos t) =
  trans (sym (+-assoc p w (sum (widths ts)))) (tiles-sum t)

-- The spelling of a span is the slice its start and width select. Over a
-- tiling these slices are the consecutive cuts of the source.
slices : List Span → List ℕ → List (List ℕ)
slices [] bs = []
slices (s ∷ ss) bs = take (width s) (drop (start s) bs) ∷ slices ss bs

slices-cut : ∀ {p q ts} → Tiles p q ts → ∀ bs →
  slices ts bs ≡ spellings (widths ts) (drop p bs)
slices-cut done bs = refl
slices-cut {p} (next {w = w} pos t) bs =
  cong (take w (drop p bs) ∷_)
    (trans (slices-cut t bs) (cong (spellings (widths _)) (sym (drop-sum p w bs))))

-- So the spellings of a tiling of the whole source reproduce it.
tiles-lossless : ∀ {ts} bs → Tiles 0 (length bs) ts → concat (slices ts bs) ≡ bs
tiles-lossless {ts} bs t =
  trans (cong concat (slices-cut t bs))
    (concat-spellings (widths ts) bs (tiles-sum t))

-- Comparisons used by the loop.
==-true : ∀ m n → (m == n) ≡ true → m ≡ n
==-true zero zero p = refl
==-true (suc m) (suc n) p = cong suc (==-true m n p)

below-unequal : ∀ {m n} → m ≤ n → (m == n) ≡ false → suc m ≤ n
below-unequal {zero} {zero} z≤n ()
below-unequal {zero} {suc n} z≤n p = s≤s z≤n
below-unequal (s≤s le) p = s≤s (below-unequal le p)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-+ʳ : ∀ m n → m ≤ m + n
≤-+ʳ zero n = z≤n
≤-+ʳ (suc m) n = s≤s (≤-+ʳ m n)

module Loop (n : ℕ) (step : ℕ → ℕ)
            (progress : ∀ p → suc p ≤ n → 1 ≤ step p)
            (within : ∀ p → suc p ≤ n → p + step p ≤ n) where

  -- The loop with fuel for its iterations.
  mutual
    loop : ℕ → ℕ → List Span
    loop zero p = []
    loop (suc f) p = at-end (p == n) f p

    at-end : Bool → ℕ → ℕ → List Span
    at-end true f p = []
    at-end false f p = span p (step p) ∷ loop f (p + step p)

  -- From any position within the source, with enough fuel, the loop tiles
  -- the rest of the source.
  loop-tiles : ∀ f p → p ≤ n → n ≤ p + f → Tiles p n (loop f p)
  loop-tiles zero p le enough = at-zero (antisym le (≤-trans enough (≡-≤ (+-zero p))))
    where
    +-zero : ∀ m → m + zero ≡ m
    +-zero zero = refl
    +-zero (suc m) = cong suc (+-zero m)
    ≡-≤ : ∀ {a c} → a ≡ c → a ≤ c
    ≡-≤ {a} refl = ≤-refl a
    antisym : ∀ {a c} → a ≤ c → c ≤ a → a ≡ c
    antisym z≤n z≤n = refl
    antisym (s≤s x) (s≤s y) = cong suc (antisym x y)
    at-zero : p ≡ n → Tiles p n []
    at-zero refl = done
  loop-tiles (suc f) p le enough = by-end (p == n) refl
    where
    by-end : ∀ b → (p == n) ≡ b → Tiles p n (at-end b f p)
    by-end true eq = at-n (==-true p n eq)
      where
      at-n : p ≡ n → Tiles p n []
      at-n refl = done
    by-end false eq =
      next (progress p lt)
        (loop-tiles f (p + step p) (within p lt) (≤-trans enough room))
      where
      lt : suc p ≤ n
      lt = below-unequal le eq
      room : p + suc f ≤ (p + step p) + f
      room = room-of (step p) (progress p lt)
        where
        ≡-≤′ : ∀ {a c} → a ≡ c → a ≤ c
        ≡-≤′ {a} refl = ≤-refl a
        +-monoʳ′ : ∀ k {a c} → a ≤ c → k + a ≤ k + c
        +-monoʳ′ zero x = x
        +-monoʳ′ (suc k) x = s≤s (+-monoʳ′ k x)
        ≤-+ˡ : ∀ w m → m ≤ w + m
        ≤-+ˡ zero m = ≤-refl m
        ≤-+ˡ (suc w) m = m≤n⇒m≤1+n (≤-+ˡ w m)
        room-of : ∀ w → 1 ≤ w → p + suc f ≤ (p + w) + f
        room-of (suc w) one =
          ≤-trans (+-monoʳ′ p (s≤s (≤-+ˡ w f))) (≡-≤′ (sym (+-assoc p (suc w) f)))

  -- `scan` from position 0 with the source length as fuel.
  scan : List Span
  scan = loop n 0

  scan-tiles : Tiles 0 n scan
  scan-tiles = loop-tiles n 0 z≤n (≤-refl n)

-- Lexing a source is lossless: for every width function with the two
-- properties, the token spellings reproduce the source, valid UTF-8 or not.
scan-lossless : ∀ bs (step : ℕ → ℕ)
  (progress : ∀ p → suc p ≤ length bs → 1 ≤ step p)
  (within : ∀ p → suc p ≤ length bs → p + step p ≤ length bs) →
  concat (slices (Loop.scan (length bs) step progress within) bs) ≡ bs
scan-lossless bs step progress within =
  tiles-lossless bs (Loop.scan-tiles (length bs) step progress within)

infixr 2 _×′_
infixr 4 _,′_

data _×′_ (A B : Set) : Set where
  _,′_ : A → B → A ×′ B

------------------------------------------------------------------------
-- The branches of scan_one

-- The byte classes of `flags`, for ASCII codes. `Utf8.is_space` holds for
-- 9 .. 13 and 32 among them; `control` for the other codes below 32 and
-- for 127; `special` for . ; { } ( ) @ ".
module Classes where

  or and : Bool → Bool → Bool
  or true b = true
  or false b = b
  and true b = b
  and false b = false

  not : Bool → Bool
  not true = false
  not false = true

  ascii-space : ℕ → Bool
  ascii-space c = or (and (8 <ᵇ c) (c <ᵇ 14)) (c == 32)

  control : ℕ → Bool
  control c = or (and (c <ᵇ 32) (not (ascii-space c))) (c == 127)

  special : ℕ → Bool
  special c =
    or (c == 46) (or (c == 59) (or (c == 123) (or (c == 125)
      (or (c == 40) (or (c == 41) (or (c == 64) (c == 34)))))))

  word : ℕ → Bool
  word c = and (c <ᵇ 128) (and (not (control c)) (and (not (ascii-space c)) (not (special c))))

  space-flag : ℕ → Bool
  space-flag c = and (c <ᵇ 128) (and (ascii-space c) (and (not (c == 10)) (not (c == 13))))

  plain : ℕ → Bool
  plain c = and (c <ᵇ 128) (and (not (c == 9)) (and (not (c == 10)) (not (c == 13))))

  -- The bytes with a one-byte branch of their own in `scan_ascii`.
  bumps : ℕ → Bool
  bumps c = or (c == 40) (or (c == 41) (or (c == 123) (or (c == 125) (or (c == 46) (or (c == 59) (c == 64))))))

  -- The ASCII bytes that reach the last branch of `scan_ascii`: not a blank
  -- or space-flagged byte, not a line end, not a control byte, not a byte
  -- with a branch of its own, and not a quote.
  reaches-word : ℕ → Bool
  reaches-word c =
    and (c <ᵇ 128) (and (not (or (c == 32) (space-flag c)))
      (and (not (c == 10)) (and (not (c == 13)) (and (not (control c))
        (and (not (bumps c)) (and (not (c == 34)) (not (c == 39))))))))

  implies : Bool → Bool → Bool
  implies true b = b
  implies false b = true

  every-below : (ℕ → Bool) → ℕ → Bool
  every-below p zero = true
  every-below p (suc k) = and (p k) (every-below p k)

  -- Every such byte has `word_flag`, so `scan_word` takes at least it.
  last-branch-is-word : every-below (λ c → implies (reaches-word c) (word c)) 128 ≡ true
  last-branch-is-word = refl

  and-left : ∀ a b → and a b ≡ true → a ≡ true
  and-left true b p = refl

  and-right : ∀ a b → and a b ≡ true → b ≡ true
  and-right true b p = p

  every-sound : ∀ p k c → every-below p k ≡ true → (c <ᵇ k) ≡ true → p c ≡ true
  every-sound p (suc k) c all lt = by (c == k) refl
    where
    by : ∀ b → (c == k) ≡ b → p c ≡ true
    by true eq = trans (cong p (==-true c k eq)) (and-left (p k) _ all)
    by false eq = every-sound p k c (and-right (p k) _ all) (below c k lt eq)
      where
      below : ∀ c k → (c <ᵇ suc k) ≡ true → (c == k) ≡ false → (c <ᵇ k) ≡ true
      below zero zero lt ()
      below zero (suc k) lt eq = refl
      below (suc c) (suc k) lt eq = below c k lt eq

  reaches-word-is-word : ∀ c → reaches-word c ≡ true → word c ≡ true
  reaches-word-is-word c reach =
    implied (every-sound (λ c → implies (reaches-word c) (word c)) 128 c last-branch-is-word
      (and-left (c <ᵇ 128) _ reach))
    where
    implied : implies (reaches-word c) (word c) ≡ true → word c ≡ true
    implied p = trans (sym (cong (λ b → implies b (word c)) reach)) p

-- Reading a byte of a source, 0 past its end.
byte-at : List ℕ → ℕ → ℕ
byte-at [] p = 0
byte-at (b ∷ bs) zero = b
byte-at (b ∷ bs) (suc p) = byte-at bs p
