{-# OPTIONS --safe --without-K #-}

module lex where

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

------------------------------------------------------------------------
-- Literate layers

-- `scan_layers` interleaves two operations on the same position. `consume
-- kind stop` advances one decoded scalar at a time while the position is
-- below `stop` and emits one token for the range it moved over, none when
-- it did not move. `code stop` runs `scan_one` while the position is below
-- `stop`. Either may end past `stop`, when a scalar or token spans it, but
-- never past the source. Every final branch of `lines` consumes or scans to
-- the source length: `code length`, `prose length`, or `reject`, which is
-- `consume Invalid length`. So prose and delimiters are kept as comment
-- trivia, and nothing between code regions is skipped.
data Op : Set where
  consume code : ℕ → Op

data _⊎′_ (A B : Set) : Set where
  left : A → A ⊎′ B
  right : B → A ⊎′ B

infixr 2 _×′_
infixr 4 _,′_

data _×′_ (A B : Set) : Set where
  _,′_ : A → B → A ×′ B

module Layers (n : ℕ) (adv step : ℕ → ℕ)
              (adv-progress : ∀ p → suc p ≤ n → 1 ≤ adv p)
              (adv-within : ∀ p → suc p ≤ n → p + adv p ≤ n)
              (progress : ∀ p → suc p ≤ n → 1 ≤ step p)
              (within : ∀ p → suc p ≤ n → p + step p ≤ n) where

  -- An operation from a position: the tokens it emits and where it stops.
  record Run : Set where
    constructor ran
    field
      tokens : List Span
      stop : ℕ

  -- Move with a width function while below the target.
  mutual
    move : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
    move w zero s p = p
    move w (suc f) s p = move-if w (p <ᵇ s) f s p

    move-if : (ℕ → ℕ) → Bool → ℕ → ℕ → ℕ → ℕ
    move-if w true f s p = move w f s (p + w p)
    move-if w false f s p = p

  mutual
    code-tokens : ℕ → ℕ → ℕ → List Span
    code-tokens zero s p = []
    code-tokens (suc f) s p = code-if (p <ᵇ s) f s p

    code-if : Bool → ℕ → ℕ → ℕ → List Span
    code-if true f s p = span p (step p) ∷ code-tokens f s (p + step p)
    code-if false f s p = []

  consume-tokens : Bool → ℕ → ℕ → List Span
  consume-tokens true p q = span p (q ∸ p) ∷ []
  consume-tokens false p q = []

  operate : Op → ℕ → Run
  operate (consume s) p = ran (consume-tokens (p <ᵇ s) p (move adv n s p)) (move adv n s p)
  operate (code s) p = ran (code-tokens n s p) (move step n s p)

  run : ℕ → List Op → List Span
  run p [] = []
  run p (op ∷ ops) = Run.tokens (operate op p) ++ˢ run (Run.stop (operate op p)) ops

  -- What a move reaches: the target or beyond it, and never past the
  -- source, with enough fuel.
  <ᵇ-true : ∀ m k → (m <ᵇ k) ≡ true → suc m ≤ k
  <ᵇ-true zero (suc k) p = s≤s z≤n
  <ᵇ-true (suc m) (suc k) p = s≤s (<ᵇ-true m k p)

  <ᵇ-false : ∀ m k → (m <ᵇ k) ≡ false → k ≤ m
  <ᵇ-false m zero p = z≤n
  <ᵇ-false (suc m) (suc k) p = s≤s (<ᵇ-false m k p)

  ≡-≤ : ∀ {a c} → a ≡ c → a ≤ c
  ≡-≤ {a} refl = ≤-refl a

  +-monoʳ : ∀ k {a c} → a ≤ c → k + a ≤ k + c
  +-monoʳ zero x = x
  +-monoʳ (suc k) x = s≤s (+-monoʳ k x)

  ≤-+ˡ : ∀ w m → m ≤ w + m
  ≤-+ˡ zero m = ≤-refl m
  ≤-+ˡ (suc w) m = m≤n⇒m≤1+n (≤-+ˡ w m)

  -- More fuel after a step of at least one byte.
  room : ∀ p f w → 1 ≤ w → p + suc f ≤ (p + w) + f
  room p f (suc w) one =
    ≤-trans (+-monoʳ p (s≤s (≤-+ˡ w f))) (≡-≤ (sym (+-assoc p (suc w) f)))

  record Reach (s p q : ℕ) : Set where
    constructor reach
    field
      after : p ≤ q
      bounded : q ≤ n
      target : suc p ≤ s → s ≤ q

  move-reach : ∀ w → (∀ p → suc p ≤ n → 1 ≤ w p) → (∀ p → suc p ≤ n → p + w p ≤ n) →
    ∀ f s p → s ≤ n → p ≤ n → n ≤ p + f → Reach s p (move w f s p)
  move-reach w pr wi zero s p sn pn enough =
    reach (≤-refl p) pn (λ lt → ≤-trans sn (≤-trans enough (≡-≤ (+-zero p))))
    where
    +-zero : ∀ m → m + zero ≡ m
    +-zero zero = refl
    +-zero (suc m) = cong suc (+-zero m)
  move-reach w pr wi (suc f) s p sn pn enough = by (p <ᵇ s) refl
    where
    by : ∀ b → (p <ᵇ s) ≡ b → Reach s p (move-if w b f s p)
    by true below = shift (move-reach w pr wi f s (p + w p) sn (wi p lt′) (≤-trans enough (room p f (w p) (pr p lt′))))
      where
      lt′ : suc p ≤ n
      lt′ = ≤-trans (<ᵇ-true p s below) sn
      shift : Reach s (p + w p) (move w f s (p + w p)) → Reach s p (move w f s (p + w p))
      shift (reach a bd tg) = reach (≤-trans (≤-+ʳ p (w p)) a) bd
        (λ _ → settle (compare′ (p + w p) s))
        where
        compare′ : ∀ m k → (k ≤ m) ⊎′ (suc m ≤ k)
        compare′ m zero = left z≤n
        compare′ zero (suc k) = right (s≤s z≤n)
        compare′ (suc m) (suc k) = lift (compare′ m k)
          where
          lift : (k ≤ m) ⊎′ (suc m ≤ k) → (suc k ≤ suc m) ⊎′ (suc (suc m) ≤ suc k)
          lift (left x) = left (s≤s x)
          lift (right x) = right (s≤s x)
        settle : (s ≤ p + w p) ⊎′ (suc (p + w p) ≤ s) → s ≤ move w f s (p + w p)
        settle (left x) = ≤-trans x a
        settle (right x) = tg x
    by false above = reach (≤-refl p) pn (λ lt → absurd lt (<ᵇ-false p s above))
      where
      absurd : suc p ≤ s → s ≤ p → s ≤ p
      absurd lt ge = ge

  -- A consume tiles the range it moved over.
  consume-tiles : ∀ s p → s ≤ n → p ≤ n →
    Tiles p (move adv n s p) (consume-tokens (p <ᵇ s) p (move adv n s p))
  consume-tiles s p sn pn = by (p <ᵇ s) refl
    where
    r = move-reach adv adv-progress adv-within n s p sn pn (≤-+ˡ p n)
    by : ∀ b → (p <ᵇ s) ≡ b → Tiles p (move adv n s p) (consume-tokens b p (move adv n s p))
    by true below = next (positive {move adv n s p} (Reach.after r) (Reach.target r (<ᵇ-true p s below)) (<ᵇ-true p s below))
      (subst-tiles (+-∸ (Reach.after r)) done)
      where
      +-∸ : ∀ {a c} → a ≤ c → a + (c ∸ a) ≡ c
      +-∸ {zero} {c} z≤n = refl
      +-∸ {suc a} {suc c} (s≤s x) = cong suc (+-∸ x)
      positive : ∀ {q} → p ≤ q → s ≤ q → suc p ≤ s → 1 ≤ q ∸ p
      positive {q} pq sq lt = gap (≤-trans lt sq)
        where
        gap : ∀ {a c} → suc a ≤ c → 1 ≤ c ∸ a
        gap {zero} {suc c} (s≤s x) = s≤s z≤n
        gap {suc a} {suc c} (s≤s x) = gap x
      subst-tiles : ∀ {a c} → a ≡ c → Tiles a a [] → Tiles a c []
      subst-tiles refl t = t
    by false above = subst-done (stays n)
      where
      stays : ∀ f → move adv f s p ≡ p
      stays zero = refl
      stays (suc f) = cong (λ b → move-if adv b f s p) above
      subst-done : ∀ {q} → q ≡ p → Tiles p q []
      subst-done refl = done

  -- A code region tiles the range its scan_one calls moved over.
  code-tiles : ∀ f s p → s ≤ n → p ≤ n → n ≤ p + f →
    Tiles p (move step f s p) (code-tokens f s p)
  code-tiles zero s p sn pn enough = done
  code-tiles (suc f) s p sn pn enough = by (p <ᵇ s) refl
    where
    by : ∀ b → (p <ᵇ s) ≡ b → Tiles p (move-if step b f s p) (code-if b f s p)
    by true below = next (progress p lt)
      (code-tiles f s (p + step p) sn (within p lt) (≤-trans enough (room p f (step p) (progress p lt))))
      where
      lt : suc p ≤ n
      lt = ≤-trans (<ᵇ-true p s below) sn
    by false above = done

  target : Op → ℕ
  target (consume s) = s
  target (code s) = s

  operate-tiles : ∀ op p → target op ≤ n → p ≤ n →
    Tiles p (Run.stop (operate op p)) (Run.tokens (operate op p)) ×′ Reach (target op) p (Run.stop (operate op p))
  operate-tiles (consume s) p sn pn =
    consume-tiles s p sn pn ,′ move-reach adv adv-progress adv-within n s p sn pn (≤-+ˡ p n)
  operate-tiles (code s) p sn pn =
    code-tiles n s p sn pn (≤-+ˡ p n) ,′ move-reach step progress within n s p sn pn (≤-+ˡ p n)

  final : ℕ → List Op → ℕ
  final p [] = p
  final p (op ∷ ops) = final (Run.stop (operate op p)) ops

  data Targets : List Op → Set where
    none : Targets []
    some : ∀ {op ops} → target op ≤ n → Targets ops → Targets (op ∷ ops)

  -- Every run of operations tiles the range from its start to where it stops.
  run-tiles : ∀ ops p → Targets ops → p ≤ n → Tiles p (final p ops) (run p ops)
  run-tiles [] p none pn = done
  run-tiles (op ∷ ops) p (some sn rest) pn = pair (operate-tiles op p sn pn)
    where
    pair : Tiles p (Run.stop (operate op p)) (Run.tokens (operate op p)) ×′ Reach (target op) p (Run.stop (operate op p)) →
      Tiles p (final p (op ∷ ops)) (run p (op ∷ ops))
    pair (t ,′ r) = tiles-++ t (run-tiles ops _ rest (Reach.bounded r))

  -- The last operation of `lines` targets the source length.
  data Ends : List Op → Set where
    here : ∀ {op} → target op ≡ n → Ends (op ∷ [])
    later : ∀ {op ops} → Ends ops → Ends (op ∷ ops)

  ends-at-n : ∀ ops p → Targets ops → Ends ops → p ≤ n → final p ops ≡ n
  ends-at-n (op ∷ []) p (some sn none) (here eq) pn =
    reached (operate-tiles op p sn pn)
    where
    antisym : ∀ {a c} → a ≤ c → c ≤ a → a ≡ c
    antisym z≤n z≤n = refl
    antisym (s≤s x) (s≤s y) = cong suc (antisym x y)
    reached : Tiles p _ _ ×′ Reach (target op) p (Run.stop (operate op p)) → Run.stop (operate op p) ≡ n
    reached (t ,′ reach after bounded tg) = antisym bounded (settle (compare-n p))
      where
      compare-n : ∀ m → (n ≤ m) ⊎′ (suc m ≤ n)
      compare-n m = cmp m n
        where
        cmp : ∀ a c → (c ≤ a) ⊎′ (suc a ≤ c)
        cmp a zero = left z≤n
        cmp zero (suc c) = right (s≤s z≤n)
        cmp (suc a) (suc c) = lift (cmp a c)
          where
          lift : (c ≤ a) ⊎′ (suc a ≤ c) → (suc c ≤ suc a) ⊎′ (suc (suc a) ≤ suc c)
          lift (left x) = left (s≤s x)
          lift (right x) = right (s≤s x)
      settle : (n ≤ p) ⊎′ (suc p ≤ n) → n ≤ Run.stop (operate op p)
      settle (left x) = ≤-trans x after
      settle (right x) = ≤-trans (≡-≤ (sym eq)) (tg (≤-trans x (≡-≤ (sym eq))))
  ends-at-n (op ∷ op′ ∷ ops) p (some sn rest) (later e) pn =
    ends-at-n (op′ ∷ ops) _ rest e (Reach.bounded (proj (operate-tiles op p sn pn)))
    where
    proj : ∀ {A B : Set} → A ×′ B → B
    proj (a ,′ b) = b

  -- So a literate scan tiles the whole source: prose, delimiters, foreign
  -- blocks and code are all kept, in order.
  layers-tiles : ∀ ops → Targets ops → Ends ops → Tiles 0 n (run 0 ops)
  layers-tiles ops targets ends =
    subst-end (ends-at-n ops 0 targets ends z≤n) (run-tiles ops 0 targets z≤n)
    where
    subst-end : ∀ {q} → q ≡ n → Tiles 0 q (run 0 ops) → Tiles 0 n (run 0 ops)
    subst-end refl t = t

-- A literate source keeps every byte: concatenating the spellings of its
-- tokens, prose and delimiters included, reproduces it.
layers-lossless : ∀ bs (adv step : ℕ → ℕ)
  (adv-progress : ∀ p → suc p ≤ length bs → 1 ≤ adv p)
  (adv-within : ∀ p → suc p ≤ length bs → p + adv p ≤ length bs)
  (progress : ∀ p → suc p ≤ length bs → 1 ≤ step p)
  (within : ∀ p → suc p ≤ length bs → p + step p ≤ length bs) ops →
  Layers.Targets (length bs) adv step adv-progress adv-within progress within ops →
  Layers.Ends (length bs) adv step adv-progress adv-within progress within ops →
  concat (slices (Layers.run (length bs) adv step adv-progress adv-within progress within 0 ops) bs) ≡ bs
layers-lossless bs adv step ap aw p w ops targets ends =
  tiles-lossless bs (Layers.layers-tiles (length bs) adv step ap aw p w ops targets ends)

-- A one-byte source with a single code region, by evaluation.
one-byte : Layers.run 1 (λ _ → 1) (λ _ → 1) (λ p lt → s≤s z≤n) (λ { zero (s≤s z≤n) → s≤s z≤n })
  (λ p lt → s≤s z≤n) (λ { zero (s≤s z≤n) → s≤s z≤n }) 0 (code 1 ∷ []) ≡ span 0 1 ∷ []
one-byte = refl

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

-- The branches over positions. `byte p` reads the source; `decode-width`,
-- `valid`, `unicode-space` and `literal-space` are what `Utf8.decode`
-- reports at a position, with the contract that `utf8.agda` proves: every
-- decode below the end consumes at least one byte and never passes the end.
-- `lambda-before` is the test of `lambda_before`. Each loop takes the source
-- length as fuel; every iteration that continues moves at least one byte.
-- The primitives check the end themselves; in `lex.ml` their callers have
-- checked it.
module Branches (n : ℕ) (byte decode-width : ℕ → ℕ)
                (valid unicode-space literal-space lambda-before : ℕ → Bool)
                (width-progress : ∀ p → suc p ≤ n → 1 ≤ decode-width p)
                (width-within : ∀ p → suc p ≤ n → p + decode-width p ≤ n) where

  open Classes using (and; or; not; word; space-flag; plain; control; bumps; reaches-word;
                      reaches-word-is-word; and-left; and-right)

  choose : Bool → ℕ → ℕ → ℕ
  choose true x y = x
  choose false x y = y

  -- `advance`: one decoded scalar, or CRLF as one step when the LF is there.
  crlf : ℕ → Bool
  crlf p = and (byte p == 13) (and (suc p <ᵇ n) (byte (suc p) == 10))

  advance : ℕ → ℕ
  advance p = choose (p <ᵇ n) (p + choose (crlf p) 2 (decode-width p)) p

  -- `bump` and the plain runs of `skip_plain`, `scan_space` and `scan_word`,
  -- one byte at a time; `text_scan` proves the word-at-a-time skip equal.
  bump : ℕ → ℕ
  bump p = choose (p <ᵇ n) (suc p) p

  skip-while : ℕ → (ℕ → Bool) → ℕ → ℕ
  skip-while zero t p = p
  skip-while (suc f) t p = choose (and (p <ᵇ n) (t (byte p))) (skip-while f t (suc p)) p

  -- A loop that skips a run, then either stops or takes one more step.
  cycle : ℕ → (ℕ → ℕ) → (ℕ → Bool) → (ℕ → ℕ) → ℕ → ℕ
  cycle zero pre c b p = p
  cycle (suc f) pre c b p = choose (c (pre p)) (cycle f pre c b (b (pre p))) (pre p)

  plain-not : ℕ → ℕ → ℕ → Bool
  plain-not first second b = and (plain b) (and (not (b == first)) (not (b == second)))

  scan-space : ℕ → ℕ
  scan-space = cycle n (skip-while n (λ b → b == 32))
    (λ q → and (q <ᵇ n) (or (space-flag (byte q)) (and (127 <ᵇ byte q) (unicode-space q))))
    advance

  word-step : ℕ → ℕ
  word-step q = choose (q <ᵇ n) (q + decode-width q) q

  scan-word : ℕ → ℕ
  scan-word = cycle n (skip-while n word)
    (λ q → and (q <ᵇ n) (and (127 <ᵇ byte q) (and (valid q) (not (unicode-space q)))))
    word-step

  scan-line-comment : ℕ → ℕ
  scan-line-comment = cycle n (skip-while n (plain-not 10 10))
    (λ q → and (q <ᵇ n) (not (or (byte q == 10) (byte q == 13))))
    advance

  starts : ℕ → ℕ → ℕ → Bool
  starts a b q = and (suc q <ᵇ n) (and (byte q == a) (byte (suc q) == b))

  -- `scan_nested`: the depth decides whether the loop goes on.
  nested-loop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  nested-loop o₁ o₂ c₁ c₂ zero d p = p
  nested-loop o₁ o₂ c₁ c₂ (suc f) zero p = p
  nested-loop o₁ o₂ c₁ c₂ (suc f) (suc d) p =
    choose (skip-while n (plain-not o₁ c₁) p <ᵇ n)
      (choose (starts o₁ o₂ (skip-while n (plain-not o₁ c₁) p))
        (nested-loop o₁ o₂ c₁ c₂ f (suc (suc d)) (advance (advance (skip-while n (plain-not o₁ c₁) p))))
        (choose (starts c₁ c₂ (skip-while n (plain-not o₁ c₁) p))
          (nested-loop o₁ o₂ c₁ c₂ f d (advance (advance (skip-while n (plain-not o₁ c₁) p))))
          (nested-loop o₁ o₂ c₁ c₂ f (suc d) (advance (skip-while n (plain-not o₁ c₁) p)))))
      (skip-while n (plain-not o₁ c₁) p)

  scan-nested : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  scan-nested o₁ o₂ c₁ c₂ p = nested-loop o₁ o₂ c₁ c₂ n 1 (advance (advance p))

  -- `scan_quoted`: an escape may be followed by a gap of spaces.
  space-at : ℕ → Bool
  space-at q = and (q <ᵇ n) (literal-space q)

  spaces : ℕ → ℕ → ℕ
  spaces zero q = q
  spaces (suc f) q = choose (space-at q) (spaces f (advance q)) q

  gap-end : ℕ → ℕ
  gap-end r = choose (and (r <ᵇ n) (byte r == 92)) (advance r) r

  mutual
    quoted-loop : ℕ → ℕ → ℕ → ℕ
    quoted-loop delimiter zero p = p
    quoted-loop delimiter (suc f) p =
      choose (skip-while n (plain-not delimiter 92) p <ᵇ n)
        (after-byte delimiter f (byte (skip-while n (plain-not delimiter 92) p))
          (advance (skip-while n (plain-not delimiter 92) p)))
        (skip-while n (plain-not delimiter 92) p)

    after-byte : ℕ → ℕ → ℕ → ℕ → ℕ
    after-byte delimiter f b q =
      choose (b == delimiter) q
        (choose (and (b == 92) (q <ᵇ n))
          (choose (space-at q) (quoted-loop delimiter f (gap-end (spaces n q)))
            (quoted-loop delimiter f (advance q)))
          (quoted-loop delimiter f q))

  scan-quoted : ℕ → ℕ → ℕ
  scan-quoted delimiter p = quoted-loop delimiter n (advance p)

  -- `scan_ascii`, by its first byte and the byte after it.
  next-byte : ℕ → ℕ
  next-byte p = choose (suc p <ᵇ n) (byte (suc p)) 0

  scan-ascii : ℕ → ℕ
  scan-ascii p =
    choose (and (byte p == 45) (next-byte p == 45)) (scan-line-comment p)
    (choose (and (byte p == 123) (next-byte p == 45)) (scan-nested 123 45 45 125 p)
    (choose (and (byte p == 123) (next-byte p == 33)) (scan-nested 123 33 33 125 p)
    (choose (bumps (byte p)) (bump p)
    (choose (byte p == 34) (scan-quoted 34 p)
    (choose (byte p == 39) (scan-quoted 39 p)
    (choose (and (byte p == 92) (lambda-before (suc p))) (bump p)
    (scan-word p)))))))

  bom : Bool
  bom = and (2 <ᵇ n) (and (byte 0 == 239) (and (byte 1 == 187) (byte 2 == 191)))

  -- `scan_one`, by the first byte.
  scan-one : ℕ → ℕ
  scan-one p =
    choose (byte p <ᵇ 128)
      (choose (or (byte p == 32) (space-flag (byte p))) (scan-space p)
      (choose (byte p == 10) (suc p)
      (choose (byte p == 13) (advance p)
      (choose (control (byte p)) (advance p)
      (scan-ascii p)))))
      (choose (and (p == 0) bom) 3
      (choose (not (valid p)) (advance p)
      (choose (unicode-space p) (scan-space p)
      (scan-word p))))

  ----------------------------------------------------------------------
  -- Every branch stays within the source and moves forward

  Within : ℕ → ℕ → Set
  Within p q = (p ≤ q) ×′ (q ≤ n)

  Mono : (ℕ → ℕ) → Set
  Mono f = ∀ p → p ≤ n → Within p (f p)

  within-trans : ∀ {p q r} → Within p q → Within q r → Within p r
  within-trans (pq ,′ qn) (qr ,′ rn) = ≤-trans pq qr ,′ rn

  stay : ∀ p → p ≤ n → Within p p
  stay p le = ≤-refl p ,′ le

  by-choice : ∀ (R : ℕ → Set) b {x y} → (b ≡ true → R x) → (b ≡ false → R y) → R (choose b x y)
  by-choice R true t f = t refl
  by-choice R false t f = f refl

  <ᵇ-true : ∀ m k → (m <ᵇ k) ≡ true → suc m ≤ k
  <ᵇ-true zero (suc k) p = s≤s z≤n
  <ᵇ-true (suc m) (suc k) p = s≤s (<ᵇ-true m k p)

  <ᵇ-of : ∀ {m k} → suc m ≤ k → (m <ᵇ k) ≡ true
  <ᵇ-of {zero} {suc k} (s≤s z≤n) = refl
  <ᵇ-of {suc m} {suc k} (s≤s le) = <ᵇ-of le

  ≤-step′ : ∀ {m k} → suc m ≤ k → m ≤ k
  ≤-step′ {zero} le = z≤n
  ≤-step′ {suc m} (s≤s le) = s≤s (≤-step′ le)

  ≡-≤ : ∀ {a c} → a ≡ c → a ≤ c
  ≡-≤ {a} refl = ≤-refl a

  plus-two : ∀ p → suc (suc p) ≡ p + 2
  plus-two zero = refl
  plus-two (suc p) = cong suc (plus-two p)

  advance-mono : Mono advance
  advance-mono p le = by-choice (Within p) (p <ᵇ n)
    (λ below → by-choice (λ w → Within p (p + w)) (crlf p)
      (λ pair → ≤-+ʳ p 2 ,′ ≤-trans (≡-≤ (sym (plus-two p)))
        (<ᵇ-true (suc p) n (and-left _ _ (and-right (byte p == 13) _ pair))))
      (λ single → ≤-+ʳ p (decode-width p) ,′ width-within p (<ᵇ-true p n below)))
    (λ above → stay p le)

  advance-progress : ∀ p → suc p ≤ n → suc p ≤ advance p
  advance-progress p lt = by-choice (λ q → suc p ≤ q) (p <ᵇ n)
    (λ below → by-choice (λ w → suc p ≤ p + w) (crlf p)
      (λ pair → ≤-trans (≤-step′ (s≤s (s≤s (≤-refl p)))) (≡-≤ (plus-two p)))
      (λ single → ≤-trans (≡-≤ (sym (+-one p))) (+-mono-one p (width-progress p lt))))
    (λ above → ⊥-absurd (trans (sym (<ᵇ-of lt)) above))
    where
    +-one : ∀ m → m + 1 ≡ suc m
    +-one zero = refl
    +-one (suc m) = cong suc (+-one m)
    +-mono-one : ∀ m {w} → 1 ≤ w → m + 1 ≤ m + w
    +-mono-one zero le = le
    +-mono-one (suc m) le = s≤s (+-mono-one m le)
    ⊥-absurd : ∀ {A : Set} → true ≡ false → A
    ⊥-absurd ()

  bump-mono : Mono bump
  bump-mono p le = by-choice (Within p) (p <ᵇ n)
    (λ below → m≤n⇒m≤1+n (≤-refl p) ,′ <ᵇ-true p n below) (λ above → stay p le)

  bump-progress : ∀ p → suc p ≤ n → suc p ≤ bump p
  bump-progress p lt = by-choice (λ q → suc p ≤ q) (p <ᵇ n) (λ _ → ≤-refl (suc p))
    (λ above → absurd (trans (sym (<ᵇ-of lt)) above))
    where
    absurd : ∀ {A : Set} → true ≡ false → A
    absurd ()

  skip-mono : ∀ f t → Mono (skip-while f t)
  skip-mono zero t p le = stay p le
  skip-mono (suc f) t p le = by-choice (Within p) (and (p <ᵇ n) (t (byte p)))
    (λ go → within-trans (m≤n⇒m≤1+n (≤-refl p) ,′ <ᵇ-true p n (and-left _ _ go))
      (skip-mono f t (suc p) (<ᵇ-true p n (and-left _ _ go))))
    (λ _ → stay p le)

  skip-progress : ∀ f t p → suc p ≤ n → t (byte p) ≡ true → suc p ≤ skip-while (suc f) t p
  skip-progress f t p lt yes =
    trans-≤ (cong (λ b → choose b (skip-while f t (suc p)) p) both)
      (Σ-fst (skip-mono f t (suc p) lt))
    where
    both : and (p <ᵇ n) (t (byte p)) ≡ true
    both = trans (cong (λ b → and b (t (byte p))) (<ᵇ-of lt)) yes
    Σ-fst : ∀ {A B : Set} → A ×′ B → A
    Σ-fst (a ,′ b) = a
    trans-≤ : ∀ {x} → x ≡ skip-while f t (suc p) → suc p ≤ skip-while f t (suc p) → suc p ≤ x
    trans-≤ refl le = le

  skip-stops : ∀ f t p → t (byte p) ≡ false → skip-while (suc f) t p ≡ p
  skip-stops f t p no =
    cong (λ b → choose b (skip-while f t (suc p)) p) (and-false (p <ᵇ n) no)
    where
    and-false : ∀ a {b} → b ≡ false → and a b ≡ false
    and-false true eq = eq
    and-false false eq = refl

  cycle-mono : ∀ f pre c b → Mono pre → (∀ q → q ≤ n → c q ≡ true → Within q (b q)) →
    Mono (cycle f pre c b)
  cycle-mono zero pre c b mp mb p le = stay p le
  cycle-mono (suc f) pre c b mp mb p le = by-choice (Within p) (c (pre p))
    (λ go → within-trans (mp p le)
      (within-trans (mb (pre p) (Σ-snd (mp p le)) go)
        (cycle-mono f pre c b mp mb (b (pre p)) (Σ-snd (mb (pre p) (Σ-snd (mp p le)) go)))))
    (λ _ → mp p le)
    where
    Σ-snd : ∀ {A B : Set} → A ×′ B → B
    Σ-snd (a ,′ b) = b

  -- What a cycle reaches: at least its first run, and at least its first
  -- step when the run is followed by one.
  cycle-pre : ∀ f pre c b → Mono pre → (∀ q → q ≤ n → c q ≡ true → Within q (b q)) →
    ∀ p → p ≤ n → pre p ≤ cycle (suc f) pre c b p
  cycle-pre f pre c b mp mb p le = by-choice (λ r → pre p ≤ r) (c (pre p))
    (λ go → ≤-trans (fst (mb (pre p) (snd (mp p le)) go))
      (fst (cycle-mono f pre c b mp mb (b (pre p)) (snd (mb (pre p) (snd (mp p le)) go)))))
    (λ _ → ≤-refl (pre p))
    where
    fst : ∀ {A B : Set} → A ×′ B → A
    fst (a ,′ x) = a
    snd : ∀ {A B : Set} → A ×′ B → B
    snd (a ,′ x) = x

  cycle-step : ∀ f pre c b → Mono pre → (∀ q → q ≤ n → c q ≡ true → Within q (b q)) →
    ∀ p → p ≤ n → c (pre p) ≡ true → b (pre p) ≤ cycle (suc f) pre c b p
  cycle-step f pre c b mp mb p le go =
    trans-≤ (cong (λ x → choose x (cycle f pre c b (b (pre p))) (pre p)) go)
      (fst (cycle-mono f pre c b mp mb (b (pre p)) (snd (mb (pre p) (snd (mp p le)) go))))
    where
    fst : ∀ {A B : Set} → A ×′ B → A
    fst (a ,′ x) = a
    snd : ∀ {A B : Set} → A ×′ B → B
    snd (a ,′ x) = x
    trans-≤ : ∀ {x} → x ≡ cycle f pre c b (b (pre p)) → b (pre p) ≤ cycle f pre c b (b (pre p)) → b (pre p) ≤ x
    trans-≤ refl le′ = le′

  fst′ : ∀ {A B : Set} → A ×′ B → A
  fst′ (a ,′ b) = a

  snd′ : ∀ {A B : Set} → A ×′ B → B
  snd′ (a ,′ b) = b

  word-step-mono : Mono word-step
  word-step-mono q le = by-choice (Within q) (q <ᵇ n)
    (λ below → ≤-+ʳ q (decode-width q) ,′ width-within q (<ᵇ-true q n below))
    (λ _ → stay q le)

  scan-space-mono : Mono scan-space
  scan-space-mono = cycle-mono n _ _ advance (skip-mono n _) (λ q le _ → advance-mono q le)

  scan-word-mono : Mono scan-word
  scan-word-mono = cycle-mono n _ _ word-step (skip-mono n _) (λ q le _ → word-step-mono q le)

  scan-line-comment-mono : Mono scan-line-comment
  scan-line-comment-mono = cycle-mono n _ _ advance (skip-mono n _) (λ q le _ → advance-mono q le)

  twice : Mono (λ q → advance (advance q))
  twice q le = within-trans (advance-mono q le) (advance-mono (advance q) (snd′ (advance-mono q le)))

  nested-mono : ∀ o₁ o₂ c₁ c₂ f d → Mono (nested-loop o₁ o₂ c₁ c₂ f d)
  nested-mono o₁ o₂ c₁ c₂ zero d p le = stay p le
  nested-mono o₁ o₂ c₁ c₂ (suc f) zero p le = stay p le
  nested-mono o₁ o₂ c₁ c₂ (suc f) (suc d) p le =
    within-trans (skip-mono n (plain-not o₁ c₁) p le)
      (by-choice (Within q) (q <ᵇ n)
        (λ _ → by-choice (Within q) (starts o₁ o₂ q)
          (λ _ → within-trans (twice q qn) (nested-mono o₁ o₂ c₁ c₂ f (suc (suc d)) _ (snd′ (twice q qn))))
          (λ _ → by-choice (Within q) (starts c₁ c₂ q)
            (λ _ → within-trans (twice q qn) (nested-mono o₁ o₂ c₁ c₂ f d _ (snd′ (twice q qn))))
            (λ _ → within-trans (advance-mono q qn)
              (nested-mono o₁ o₂ c₁ c₂ f (suc d) _ (snd′ (advance-mono q qn))))))
        (λ _ → stay q qn))
    where
    q = skip-while n (plain-not o₁ c₁) p
    qn = snd′ (skip-mono n (plain-not o₁ c₁) p le)

  scan-nested-mono : ∀ o₁ o₂ c₁ c₂ → Mono (scan-nested o₁ o₂ c₁ c₂)
  scan-nested-mono o₁ o₂ c₁ c₂ p le =
    within-trans (twice p le) (nested-mono o₁ o₂ c₁ c₂ n 1 _ (snd′ (twice p le)))

  spaces-mono : ∀ f → Mono (spaces f)
  spaces-mono zero q le = stay q le
  spaces-mono (suc f) q le = by-choice (Within q) (space-at q)
    (λ _ → within-trans (advance-mono q le) (spaces-mono f _ (snd′ (advance-mono q le))))
    (λ _ → stay q le)

  gap-end-mono : Mono gap-end
  gap-end-mono r le = by-choice (Within r) (and (r <ᵇ n) (byte r == 92))
    (λ _ → advance-mono r le) (λ _ → stay r le)

  mutual
    quoted-mono : ∀ d f → Mono (quoted-loop d f)
    quoted-mono d zero p le = stay p le
    quoted-mono d (suc f) p le =
      within-trans (skip-mono n (plain-not d 92) p le)
        (by-choice (Within q) (q <ᵇ n)
          (λ _ → within-trans (advance-mono q qn)
            (after-mono d f (byte q) (advance q) (snd′ (advance-mono q qn))))
          (λ _ → stay q qn))
      where
      q = skip-while n (plain-not d 92) p
      qn = snd′ (skip-mono n (plain-not d 92) p le)

    after-mono : ∀ d f b q → q ≤ n → Within q (after-byte d f b q)
    after-mono d f b q le = by-choice (Within q) (b == d) (λ _ → stay q le)
      (λ _ → by-choice (Within q) (and (b == 92) (q <ᵇ n))
        (λ _ → by-choice (Within q) (space-at q)
          (λ _ → within-trans (spaces-mono n q le)
            (within-trans (gap-end-mono _ (snd′ (spaces-mono n q le)))
              (quoted-mono d f _ (snd′ (gap-end-mono _ (snd′ (spaces-mono n q le)))))))
          (λ _ → within-trans (advance-mono q le) (quoted-mono d f _ (snd′ (advance-mono q le)))))
        (λ _ → quoted-mono d f q le))

  scan-quoted-mono : ∀ d → Mono (scan-quoted d)
  scan-quoted-mono d p le =
    within-trans (advance-mono p le) (quoted-mono d n _ (snd′ (advance-mono p le)))

  scan-ascii-mono : Mono scan-ascii
  scan-ascii-mono p le =
    by-choice (Within p) (and (byte p == 45) (next-byte p == 45)) (λ _ → scan-line-comment-mono p le) λ _ →
    by-choice (Within p) (and (byte p == 123) (next-byte p == 45)) (λ _ → scan-nested-mono 123 45 45 125 p le) λ _ →
    by-choice (Within p) (and (byte p == 123) (next-byte p == 33)) (λ _ → scan-nested-mono 123 33 33 125 p le) λ _ →
    by-choice (Within p) (bumps (byte p)) (λ _ → bump-mono p le) λ _ →
    by-choice (Within p) (byte p == 34) (λ _ → scan-quoted-mono 34 p le) λ _ →
    by-choice (Within p) (byte p == 39) (λ _ → scan-quoted-mono 39 p le) λ _ →
    by-choice (Within p) (and (byte p == 92) (lambda-before (suc p))) (λ _ → bump-mono p le) λ _ →
    scan-word-mono p le

  -- Below the end the source length is a successor, so every loop runs.
  data Successor : Set where
    successor : ∀ m → n ≡ suc m → Successor

  successor-of : ∀ {p} → suc p ≤ n → Successor
  successor-of {p} lt = by n refl lt
    where
    by : ∀ k → n ≡ k → suc p ≤ k → Successor
    by (suc m) eq le = successor m eq

  at-fuel : ∀ {p} (F : ℕ → Set) → suc p ≤ n → (∀ m → F (suc m)) → F n
  at-fuel {p} F lt all = go (successor-of lt)
    where
    go : Successor → F n
    go (successor m eq) = subst′ (sym eq) (all m)
      where
      subst′ : ∀ {a c} → a ≡ c → F a → F c
      subst′ refl x = x

  skip-stops-any : ∀ f t p → t (byte p) ≡ false → skip-while f t p ≡ p
  skip-stops-any zero t p no = refl
  skip-stops-any (suc f) t p no = skip-stops f t p no

  skip-moves : ∀ t p → suc p ≤ n → t (byte p) ≡ true → suc p ≤ skip-while n t p
  skip-moves t p lt yes = at-fuel (λ f → suc p ≤ skip-while f t p) lt
    (λ m → skip-progress m t p lt yes)

  cycle-run : ∀ pre c b → Mono pre → (∀ q → q ≤ n → c q ≡ true → Within q (b q)) →
    ∀ p → suc p ≤ n → pre p ≤ cycle n pre c b p
  cycle-run pre c b mp mb p lt = at-fuel (λ f → pre p ≤ cycle f pre c b p) lt
    (λ m → cycle-pre m pre c b mp mb p (≤-step′ lt))

  cycle-steps : ∀ pre c b → Mono pre → (∀ q → q ≤ n → c q ≡ true → Within q (b q)) →
    ∀ p → suc p ≤ n → c (pre p) ≡ true → b (pre p) ≤ cycle n pre c b p
  cycle-steps pre c b mp mb p lt go = at-fuel (λ f → b (pre p) ≤ cycle f pre c b p) lt
    (λ m → cycle-step m pre c b mp mb p (≤-step′ lt) go)

  -- Facts about a byte from 128 and about the conditions of the branches.
  not-true : ∀ {b} → b ≡ false → not b ≡ true
  not-true refl = refl

  and-true : ∀ {a b} → a ≡ true → b ≡ true → and a b ≡ true
  and-true refl refl = refl

  or-left : ∀ {a} b → a ≡ true → or a b ≡ true
  or-left b refl = refl

  or-right : ∀ a {b} → a ≡ false → b ≡ true → or a b ≡ true
  or-right false refl refl = refl

  ==-other : ∀ {c} k → suc k ≤ c → (c == k) ≡ false
  ==-other {suc c} zero le = refl
  ==-other {suc c} (suc k) (s≤s le) = ==-other k le

  high-byte : ∀ c → (c <ᵇ 128) ≡ false → 128 ≤ c
  high-byte c no = from c 128 no
    where
    from : ∀ c k → (c <ᵇ k) ≡ false → k ≤ c
    from c zero p = z≤n
    from zero (suc k) ()
    from (suc c) (suc k) p = s≤s (from c k p)

  high-not-word : ∀ c → (c <ᵇ 128) ≡ false → word c ≡ false
  high-not-word c no =
    cong (λ b → and b (and (not (control c)) (and (not (Classes.ascii-space c)) (not (Classes.special c))))) no

  high-not-space-flag : ∀ c → (c <ᵇ 128) ≡ false → space-flag c ≡ false
  high-not-space-flag c no =
    cong (λ b → and b (and (Classes.ascii-space c) (and (not (c == 10)) (not (c == 13))))) no

  high-above : ∀ c → (c <ᵇ 128) ≡ false → (127 <ᵇ c) ≡ true
  high-above c no = <ᵇ-of (high-byte c no)

  -- The conditions under which `scan_ascii` reaches `scan_word`.
  reach-intro : ∀ (a b d e f g h i : Bool) → a ≡ true → b ≡ false → d ≡ false → e ≡ false →
    f ≡ false → g ≡ false → h ≡ false → i ≡ false →
    and a (and (not b) (and (not d) (and (not e) (and (not f) (and (not g) (and (not h) (not i))))))) ≡ true
  reach-intro true false false false false false false false refl refl refl refl refl refl refl refl = refl

  ----------------------------------------------------------------------
  -- The progress of each branch

  space-progress : ∀ p → suc p ≤ n →
    or (byte p == 32) (or (space-flag (byte p)) (and (127 <ᵇ byte p) (unicode-space p))) ≡ true →
    suc p ≤ scan-space p
  space-progress p lt starts′ = by (byte p == 32) refl
    where
    pre = skip-while n (λ b → b == 32)
    cond = λ q → and (q <ᵇ n) (or (space-flag (byte q)) (and (127 <ᵇ byte q) (unicode-space q)))
    mono-b = λ q le (_ : cond q ≡ true) → advance-mono q le
    by : ∀ b → (byte p == 32) ≡ b → suc p ≤ scan-space p
    by true blank = ≤-trans (skip-moves (λ b → b == 32) p lt blank)
      (cycle-run pre cond advance (skip-mono n _) mono-b p lt)
    by false other =
      ≤-trans (advance-progress p lt)
        (subst-≤ (cong advance (skip-stops-any n (λ b → b == 32) p other))
          (cycle-steps pre cond advance (skip-mono n _) mono-b p lt
            (subst-cond (skip-stops-any n (λ b → b == 32) p other)
              (and-true (<ᵇ-of lt) (rest starts′)))))
      where
      rest : or (byte p == 32) (or (space-flag (byte p)) (and (127 <ᵇ byte p) (unicode-space p))) ≡ true →
        or (space-flag (byte p)) (and (127 <ᵇ byte p) (unicode-space p)) ≡ true
      rest e = trans (sym (cong (λ b → or b (or (space-flag (byte p)) (and (127 <ᵇ byte p) (unicode-space p)))) other)) e
      subst-≤ : ∀ {x y z} → x ≡ y → x ≤ z → y ≤ z
      subst-≤ refl le = le
      subst-cond : ∀ {q r} → q ≡ r → cond r ≡ true → cond q ≡ true
      subst-cond refl c = c

  word-progress : ∀ p → suc p ≤ n →
    or (word (byte p)) (and (127 <ᵇ byte p) (and (valid p) (not (unicode-space p)))) ≡ true →
    suc p ≤ scan-word p
  word-progress p lt starts′ = by (word (byte p)) refl
    where
    pre = skip-while n word
    cond = λ q → and (q <ᵇ n) (and (127 <ᵇ byte q) (and (valid q) (not (unicode-space q))))
    mono-b = λ q le (_ : cond q ≡ true) → word-step-mono q le
    by : ∀ b → word (byte p) ≡ b → suc p ≤ scan-word p
    by true w = ≤-trans (skip-moves word p lt w)
      (cycle-run pre cond word-step (skip-mono n _) mono-b p lt)
    by false other =
      ≤-trans step-moves
        (subst-≤ (cong word-step (skip-stops-any n word p other))
          (cycle-steps pre cond word-step (skip-mono n _) mono-b p lt
            (subst-cond (skip-stops-any n word p other)
              (and-true (<ᵇ-of lt)
                (trans (sym (cong (λ b → or b (and (127 <ᵇ byte p) (and (valid p) (not (unicode-space p))))) other)) starts′)))))
      where
      step-moves : suc p ≤ word-step p
      step-moves = by-choice (λ q → suc p ≤ q) (p <ᵇ n)
        (λ _ → ≤-trans (≡-≤ (sym (one p))) (+-monoʳ p (width-progress p lt)))
        (λ above → absurd (trans (sym (<ᵇ-of lt)) above))
        where
        one : ∀ m → m + 1 ≡ suc m
        one zero = refl
        one (suc m) = cong suc (one m)
        +-monoʳ : ∀ k {a c} → a ≤ c → k + a ≤ k + c
        +-monoʳ zero x = x
        +-monoʳ (suc k) x = s≤s (+-monoʳ k x)
        absurd : ∀ {A : Set} → true ≡ false → A
        absurd ()
      subst-≤ : ∀ {x y z} → x ≡ y → x ≤ z → y ≤ z
      subst-≤ refl le = le
      subst-cond : ∀ {q r} → q ≡ r → cond r ≡ true → cond q ≡ true
      subst-cond refl c = c

  line-comment-progress : ∀ p → suc p ≤ n → byte p ≡ 45 → suc p ≤ scan-line-comment p
  line-comment-progress p lt dash =
    ≤-trans (skip-moves (plain-not 10 10) p lt (cong (plain-not 10 10) dash))
      (cycle-run (skip-while n (plain-not 10 10)) _ advance (skip-mono n _)
        (λ q le _ → advance-mono q le) p lt)

  nested-progress : ∀ o₁ o₂ c₁ c₂ p → suc p ≤ n → suc p ≤ scan-nested o₁ o₂ c₁ c₂ p
  nested-progress o₁ o₂ c₁ c₂ p lt =
    ≤-trans (advance-progress p lt)
      (≤-trans (fst′ (advance-mono (advance p) (snd′ (advance-mono p (≤-step′ lt)))))
        (fst′ (nested-mono o₁ o₂ c₁ c₂ n 1 _ (snd′ (twice p (≤-step′ lt))))))

  quoted-progress : ∀ d p → suc p ≤ n → suc p ≤ scan-quoted d p
  quoted-progress d p lt =
    ≤-trans (advance-progress p lt) (fst′ (quoted-mono d n _ (snd′ (advance-mono p (≤-step′ lt)))))

  ascii-progress : ∀ p → suc p ≤ n → (byte p <ᵇ 128) ≡ true →
    or (byte p == 32) (space-flag (byte p)) ≡ false → (byte p == 10) ≡ false →
    (byte p == 13) ≡ false → control (byte p) ≡ false → suc p ≤ scan-ascii p
  ascii-progress p lt low sp lf cr ctl =
    by-choice R (and (byte p == 45) (next-byte p == 45))
      (λ e → line-comment-progress p lt (==-true _ _ (and-left _ _ e))) λ _ →
    by-choice R (and (byte p == 123) (next-byte p == 45)) (λ _ → nested-progress 123 45 45 125 p lt) λ _ →
    by-choice R (and (byte p == 123) (next-byte p == 33)) (λ _ → nested-progress 123 33 33 125 p lt) λ _ →
    by-choice R (bumps (byte p)) (λ _ → bump-progress p lt) λ bp →
    by-choice R (byte p == 34) (λ _ → quoted-progress 34 p lt) λ q2 →
    by-choice R (byte p == 39) (λ _ → quoted-progress 39 p lt) λ q1 →
    by-choice R (and (byte p == 92) (lambda-before (suc p))) (λ _ → bump-progress p lt) λ _ →
    word-progress p lt (or-left _ (reaches-word-is-word (byte p)
      (reach-intro _ _ _ _ _ _ _ _ low sp lf cr ctl bp q2 q1)))
    where
    R = λ q → suc p ≤ q

  -- So every branch of `scan_one` moves at least one byte and stays
  -- within the source.
  scan-one-progress : ∀ p → suc p ≤ n → suc p ≤ scan-one p
  scan-one-progress p lt =
    by-choice R (byte p <ᵇ 128)
      (λ low →
        by-choice R (or (byte p == 32) (space-flag (byte p)))
          (λ sp → space-progress p lt (space-start sp)) λ sp →
        by-choice R (byte p == 10) (λ _ → ≤-refl (suc p)) λ lf →
        by-choice R (byte p == 13) (λ _ → advance-progress p lt) λ cr →
        by-choice R (control (byte p)) (λ _ → advance-progress p lt) λ ctl →
        ascii-progress p lt low sp lf cr ctl)
      (λ high →
        by-choice R (and (p == 0) bom) (λ b → three (==-true p 0 (and-left _ _ b))) λ _ →
        by-choice R (not (valid p)) (λ _ → advance-progress p lt) λ ok →
        by-choice R (unicode-space p)
          (λ us → space-progress p lt
            (or-right _ (==-other 32 (≤-trans (s≤s (≤-+ʳ 32 95)) (high-byte (byte p) high)))
              (or-right _ (high-not-space-flag (byte p) high) (and-true (high-above (byte p) high) us)))) λ nus →
        word-progress p lt
          (or-right _ (high-not-word (byte p) high)
            (and-true (high-above (byte p) high) (and-true (valid-of ok) (not-true nus)))))
    where
    R = λ q → suc p ≤ q
    three : p ≡ 0 → suc p ≤ 3
    three refl = s≤s z≤n
    valid-of : not (valid p) ≡ false → valid p ≡ true
    valid-of e = by (valid p) refl e
      where
      by : ∀ b → valid p ≡ b → not b ≡ false → valid p ≡ true
      by true eq _ = eq
      by false eq ()
    space-start : or (byte p == 32) (space-flag (byte p)) ≡ true →
      or (byte p == 32) (or (space-flag (byte p)) (and (127 <ᵇ byte p) (unicode-space p))) ≡ true
    space-start e = by (byte p == 32) refl
      where
      by : ∀ b → (byte p == 32) ≡ b →
        or (byte p == 32) (or (space-flag (byte p)) (and (127 <ᵇ byte p) (unicode-space p))) ≡ true
      by true eq = or-left _ eq
      by false eq = or-right _ eq (or-left _ (trans (sym (cong (λ b → or b (space-flag (byte p))) eq)) e))

  scan-one-within : ∀ p → suc p ≤ n → scan-one p ≤ n
  scan-one-within p lt =
    by-choice R (byte p <ᵇ 128)
      (λ _ →
        by-choice R (or (byte p == 32) (space-flag (byte p))) (λ _ → snd′ (scan-space-mono p le)) λ _ →
        by-choice R (byte p == 10) (λ _ → lt) λ _ →
        by-choice R (byte p == 13) (λ _ → snd′ (advance-mono p le)) λ _ →
        by-choice R (control (byte p)) (λ _ → snd′ (advance-mono p le)) λ _ →
        snd′ (scan-ascii-mono p le))
      (λ _ →
        by-choice R (and (p == 0) bom) (λ b → <ᵇ-true 2 n (and-left _ _ (and-right (p == 0) _ b))) λ _ →
        by-choice R (not (valid p)) (λ _ → snd′ (advance-mono p le)) λ _ →
        by-choice R (unicode-space p) (λ _ → snd′ (scan-space-mono p le)) λ _ →
        snd′ (scan-word-mono p le))
    where
    R = λ q → q ≤ n
    le = ≤-step′ lt

  -- The width between consecutive boundaries.
  token-width : ℕ → ℕ
  token-width p = scan-one p ∸ p

  ∸-gap : ∀ {a c} → a ≤ c → a + (c ∸ a) ≡ c
  ∸-gap {zero} {c} z≤n = refl
  ∸-gap {suc a} {suc c} (s≤s x) = cong suc (∸-gap x)

  gap-positive : ∀ {a c} → suc a ≤ c → 1 ≤ c ∸ a
  gap-positive {zero} {suc c} (s≤s x) = s≤s z≤n
  gap-positive {suc a} {suc c} (s≤s x) = gap-positive x

  token-width-positive : ∀ p → suc p ≤ n → 1 ≤ token-width p
  token-width-positive p lt = gap-positive (scan-one-progress p lt)

  token-width-within : ∀ p → suc p ≤ n → p + token-width p ≤ n
  token-width-within p lt =
    ≤-trans (≡-≤ (∸-gap (≤-step′ (scan-one-progress p lt)))) (scan-one-within p lt)

  -- So the scanner as written tiles every source.
  scanner-tiles : Tiles 0 n (Loop.scan n token-width token-width-positive token-width-within)
  scanner-tiles = Loop.scan-tiles n token-width token-width-positive token-width-within

-- Reading a byte of a source, 0 past its end.
byte-at : List ℕ → ℕ → ℕ
byte-at [] p = 0
byte-at (b ∷ bs) zero = b
byte-at (b ∷ bs) (suc p) = byte-at bs p

-- `scan` with the branches of `scan_one` is lossless for every source and
-- every decoder with the contract of `utf8.agda`.
scanner-lossless : ∀ bs (decode-width : ℕ → ℕ) (valid unicode-space literal-space lambda-before : ℕ → Bool)
  (width-progress : ∀ p → suc p ≤ length bs → 1 ≤ decode-width p)
  (width-within : ∀ p → suc p ≤ length bs → p + decode-width p ≤ length bs) →
  let open Branches (length bs) (byte-at bs) decode-width valid unicode-space literal-space
                    lambda-before width-progress width-within
        using (token-width; token-width-positive; token-width-within) in
  concat (slices (Loop.scan (length bs) token-width token-width-positive token-width-within) bs) ≡ bs
scanner-lossless bs decode-width valid unicode-space literal-space lambda-before wp ww =
  tiles-lossless bs
    (Branches.scanner-tiles (length bs) (byte-at bs) decode-width valid unicode-space literal-space
      lambda-before wp ww)

------------------------------------------------------------------------
-- Lines and columns

-- `advance` moves the line and column by one scalar. A line feed or a
-- carriage return starts the next line at column 1; CRLF moves two bytes
-- and counts once. A tab moves to `column + (8 - ((column - 1) land 7))`.
-- Every other scalar, a malformed byte included, moves one column. The bulk
-- paths of `skip_plain`, `scan_word` and `scan_space` add the bytes they
-- skip to the column. Those bytes are plain ASCII: one scalar and one
-- column each.
data Scalar : Set where
  line-end tab other : Scalar

record Place : Set where
  constructor place
  field
    line column : ℕ

-- `n land 7` for a natural number, and the quotient it leaves.
rem8 : ℕ → ℕ
rem8 (suc (suc (suc (suc (suc (suc (suc (suc n)))))))) = rem8 n
rem8 n = n

div8 : ℕ → ℕ
div8 (suc (suc (suc (suc (suc (suc (suc (suc n)))))))) = suc (div8 n)
div8 n = zero

eight-times : ℕ → ℕ
eight-times zero = zero
eight-times (suc q) = 8 + eight-times q

rem8-split : ∀ n → n ≡ rem8 n + eight-times (div8 n)
rem8-split zero = refl
rem8-split (suc zero) = refl
rem8-split (suc (suc zero)) = refl
rem8-split (suc (suc (suc zero))) = refl
rem8-split (suc (suc (suc (suc zero)))) = refl
rem8-split (suc (suc (suc (suc (suc zero))))) = refl
rem8-split (suc (suc (suc (suc (suc (suc zero)))))) = refl
rem8-split (suc (suc (suc (suc (suc (suc (suc zero))))))) = refl
rem8-split (suc (suc (suc (suc (suc (suc (suc (suc n)))))))) =
  trans (cong (λ m → 8 + m) (rem8-split n)) (interchange 8 (rem8 n) (eight-times (div8 n)))
  where
  interchange : ∀ a b c → a + (b + c) ≡ b + (a + c)
  interchange a b c =
    trans (sym (+-assoc a b c)) (trans (cong (λ x → x + c) (+-comm a b)) (+-assoc b a c))
    where
    +-comm : ∀ x y → x + y ≡ y + x
    +-comm zero y = sym (+-zero y)
      where
      +-zero : ∀ m → m + zero ≡ m
      +-zero zero = refl
      +-zero (suc m) = cong suc (+-zero m)
    +-comm (suc x) y = trans (cong suc (+-comm x y)) (sym (+-suc y x))

rem8-below : ∀ n → suc (rem8 n) ≤ 8
rem8-below zero = s≤s z≤n
rem8-below (suc zero) = s≤s (s≤s z≤n)
rem8-below (suc (suc zero)) = s≤s (s≤s (s≤s z≤n))
rem8-below (suc (suc (suc zero))) = s≤s (s≤s (s≤s (s≤s z≤n)))
rem8-below (suc (suc (suc (suc zero)))) = s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))
rem8-below (suc (suc (suc (suc (suc zero))))) = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
rem8-below (suc (suc (suc (suc (suc (suc zero)))))) = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
rem8-below (suc (suc (suc (suc (suc (suc (suc zero))))))) = ≤-refl 8
rem8-below (suc (suc (suc (suc (suc (suc (suc (suc n)))))))) = rem8-below n

tab-stop : ℕ → ℕ
tab-stop c = c + (8 ∸ rem8 (c ∸ 1))

-- A tab from column 1 + m moves to column 1 + 8 (q + 1), where q is m's
-- quotient by 8: the next tab stop strictly after it, at most eight
-- columns on.
∸-gap′ : ∀ {a c} → a ≤ c → a + (c ∸ a) ≡ c
∸-gap′ {zero} {c} z≤n = refl
∸-gap′ {suc a} {suc c} (s≤s x) = cong suc (∸-gap′ x)

tab-stop-next : ∀ m → tab-stop (suc m) ≡ suc (eight-times (suc (div8 m)))
tab-stop-next m =
  cong suc (trans (cong (λ x → x + (8 ∸ rem8 m)) (rem8-split m))
    (trans (+-assoc (rem8 m) (eight-times (div8 m)) (8 ∸ rem8 m))
      (trans (cong (rem8 m +_) (+-comm′ (eight-times (div8 m)) (8 ∸ rem8 m)))
        (trans (sym (+-assoc (rem8 m) (8 ∸ rem8 m) (eight-times (div8 m))))
          (cong (_+ eight-times (div8 m)) (∸-gap′ (≤-step″ (rem8-below m))))))))
  where
  ≤-step″ : ∀ {a c} → suc a ≤ c → a ≤ c
  ≤-step″ {zero} le = z≤n
  ≤-step″ {suc a} (s≤s le) = s≤s (≤-step″ le)
  +-comm′ : ∀ x y → x + y ≡ y + x
  +-comm′ zero y = sym (+-zero′ y)
    where
    +-zero′ : ∀ k → k + zero ≡ k
    +-zero′ zero = refl
    +-zero′ (suc k) = cong suc (+-zero′ k)
  +-comm′ (suc x) y = trans (cong suc (+-comm′ x y)) (sym (+-suc y x))

-- So the column after a tab is one past a multiple of eight …
tab-stop-aligned : ∀ m → rem8 (tab-stop (suc m) ∸ 1) ≡ 0
tab-stop-aligned m = trans (cong (λ c → rem8 (c ∸ 1)) (tab-stop-next m)) (aligned (suc (div8 m)))
  where
  aligned : ∀ q → rem8 (eight-times q) ≡ 0
  aligned zero = refl
  aligned (suc q) = aligned q

-- … strictly after the column, and at most eight columns on.
tab-stop-moves : ∀ c → suc c ≤ tab-stop c
tab-stop-moves c = ≤-trans (≡-≤″ (sym (+-one c))) (+-monoʳ″ c (gap-one (rem8 (c ∸ 1)) (rem8-below (c ∸ 1))))
  where
  ≡-≤″ : ∀ {a b} → a ≡ b → a ≤ b
  ≡-≤″ {a} refl = ≤-refl a
  +-one : ∀ k → k + 1 ≡ suc k
  +-one zero = refl
  +-one (suc k) = cong suc (+-one k)
  +-monoʳ″ : ∀ k {a b} → a ≤ b → k + a ≤ k + b
  +-monoʳ″ zero x = x
  +-monoʳ″ (suc k) x = s≤s (+-monoʳ″ k x)
  gap-one : ∀ r → suc r ≤ 8 → 1 ≤ 8 ∸ r
  gap-one r le = positive-gap le
    where
    positive-gap : ∀ {a b} → suc a ≤ b → 1 ≤ b ∸ a
    positive-gap {zero} {suc b} (s≤s x) = s≤s z≤n
    positive-gap {suc a} {suc b} (s≤s x) = positive-gap x

-- One scalar, as `advance` moves the place.
step-place : Place → Scalar → Place
step-place (place l c) line-end = place (suc l) 1
step-place (place l c) tab = place l (tab-stop c)
step-place (place l c) other = place l (suc c)

infixr 5 _++ᶜ_

_++ᶜ_ : List Scalar → List Scalar → List Scalar
[] ++ᶜ ys = ys
(x ∷ xs) ++ᶜ ys = x ∷ (xs ++ᶜ ys)

walk : Place → List Scalar → Place
walk p [] = p
walk p (s ∷ ss) = walk (step-place p s) ss

-- Walking a prefix and then the rest is walking both: the place a token
-- records is the walk over every scalar before it.
walk-++ : ∀ p xs ys → walk p (xs ++ᶜ ys) ≡ walk (walk p xs) ys
walk-++ p [] ys = refl
walk-++ p (x ∷ xs) ys = walk-++ (step-place p x) xs ys

-- A run of plain scalars moves the column by its length and keeps the
-- line, as the bulk paths add `position - start`.
plains : ℕ → List Scalar
plains zero = []
plains (suc k) = other ∷ plains k

walk-plains : ∀ l c k → walk (place l c) (plains k) ≡ place l (c + k)
walk-plains l c zero = cong (place l) (sym (+-zero c))
  where
  +-zero : ∀ m → m + zero ≡ m
  +-zero zero = refl
  +-zero (suc m) = cong suc (+-zero m)
walk-plains l c (suc k) = trans (walk-plains l (suc c) k) (cong (place l) (sym (+-suc c k)))

-- The line is one more than the line ends walked over.
ends : List Scalar → ℕ
ends [] = zero
ends (line-end ∷ ss) = suc (ends ss)
ends (tab ∷ ss) = ends ss
ends (other ∷ ss) = ends ss

walk-line : ∀ p ss → Place.line (walk p ss) ≡ Place.line p + ends ss
walk-line (place l c) [] = sym (+-zero l)
  where
  +-zero : ∀ m → m + zero ≡ m
  +-zero zero = refl
  +-zero (suc m) = cong suc (+-zero m)
walk-line (place l c) (line-end ∷ ss) = trans (walk-line (place (suc l) 1) ss) (sym (+-suc l (ends ss)))
walk-line (place l c) (tab ∷ ss) = walk-line (place l (tab-stop c)) ss
walk-line (place l c) (other ∷ ss) = walk-line (place l (suc c)) ss

-- The scalars of a byte string as `advance` takes them: CR LF is one line
-- end, a lone CR or LF is one, a tab is a tab, and every other byte stands
-- for itself; multi-byte scalars count once by `scan_word` and `advance`.
-- For ASCII text this is exact; the tests cover multi-byte scalars.
ascii-scalars : List ℕ → List Scalar
ascii-scalars [] = []
ascii-scalars (13 ∷ 10 ∷ bs) = line-end ∷ ascii-scalars bs
ascii-scalars (b ∷ bs) =
  choose′ (b == 10) line-end (choose′ (b == 13) line-end (choose′ (b == 9) tab other))
    ∷ ascii-scalars bs
  where
  choose′ : Bool → Scalar → Scalar → Scalar
  choose′ true x y = x
  choose′ false x y = y

-- CRLF counts as one line end, so Windows and Unix text agree on lines.
crlf-once : ∀ bs → ends (ascii-scalars (13 ∷ 10 ∷ bs)) ≡ suc (ends (ascii-scalars bs))
crlf-once bs = refl

------------------------------------------------------------------------
-- Markup modes

-- Under `--html-syntax`, `scan_one` reads the innermost frame of a mode
-- stack before it reads a byte: Agda with no frame or inside a splice,
-- text between tags, or the inside of a tag. A token may push or pop
-- frames. So the scanner that a token starts with depends on the state that
-- the tokens before it left, as well as on its own position: `begin` takes
-- the mode. The loop below takes any state, any choice of scanner from the
-- state and the position, and any change of state after a token. Its
-- tiling holds for all of them, so the frames and their transitions do not
-- matter to tiling, only that every scanner moves forward within the
-- source. Without the option the state never leaves the Agda mode, so
-- every token is the one `scan_one` scans in `Branches`.
module Moded-loop {M : Set} (n : ℕ) (step : M → ℕ → ℕ) (after : M → ℕ → M)
                  (progress : ∀ m p → suc p ≤ n → 1 ≤ step m p)
                  (within : ∀ m p → suc p ≤ n → p + step m p ≤ n) where

  mutual
    loop : ℕ → M → ℕ → List Span
    loop zero m p = []
    loop (suc f) m p = at-end (p == n) f m p

    at-end : Bool → ℕ → M → ℕ → List Span
    at-end true f m p = []
    at-end false f m p = span p (step m p) ∷ loop f (after m p) (p + step m p)

  +-zero : ∀ k → k + zero ≡ k
  +-zero zero = refl
  +-zero (suc k) = cong suc (+-zero k)

  ≡-≤ : ∀ {a c} → a ≡ c → a ≤ c
  ≡-≤ {a} refl = ≤-refl a

  antisym : ∀ {a c} → a ≤ c → c ≤ a → a ≡ c
  antisym z≤n z≤n = refl
  antisym (s≤s x) (s≤s y) = cong suc (antisym x y)

  +-monoʳ : ∀ k {a c} → a ≤ c → k + a ≤ k + c
  +-monoʳ zero x = x
  +-monoʳ (suc k) x = s≤s (+-monoʳ k x)

  ≤-+ˡ : ∀ w k → k ≤ w + k
  ≤-+ˡ zero k = ≤-refl k
  ≤-+ˡ (suc w) k = m≤n⇒m≤1+n (≤-+ˡ w k)

  -- More fuel after a step of at least one byte.
  room : ∀ p f w → 1 ≤ w → p + suc f ≤ (p + w) + f
  room p f (suc w) one =
    ≤-trans (+-monoʳ p (s≤s (≤-+ˡ w f))) (≡-≤ (sym (+-assoc p (suc w) f)))

  -- From any state and position within the source, with enough fuel, the
  -- loop tiles the rest of the source.
  loop-tiles : ∀ f m p → p ≤ n → n ≤ p + f → Tiles p n (loop f m p)
  loop-tiles zero m p le enough =
    at-n (antisym le (≤-trans enough (≡-≤ (+-zero p))))
    where
    at-n : p ≡ n → Tiles p n []
    at-n refl = done
  loop-tiles (suc f) m p le enough = by-end (p == n) refl
    where
    by-end : ∀ b → (p == n) ≡ b → Tiles p n (at-end b f m p)
    by-end true eq = at-n (==-true p n eq)
      where
      at-n : p ≡ n → Tiles p n []
      at-n refl = done
    by-end false eq =
      next (progress m p lt)
        (loop-tiles f (after m p) (p + step m p) (within m p lt)
          (≤-trans enough (room p f (step m p) (progress m p lt))))
      where
      lt : suc p ≤ n
      lt = below-unequal le eq

  -- `scan` from position 0 in a starting state, with the source length as
  -- fuel.
  scan : M → List Span
  scan m = loop n m 0

  scan-tiles : ∀ m → Tiles 0 n (scan m)
  scan-tiles m = loop-tiles n m 0 z≤n (≤-refl n)

-- Which scanner a markup mode runs.
data Mode : Set where
  agda content tag : Mode

-- The markup branches over positions, from the primitives of `Branches`.
-- `content` and `tag` are `scan_content` and `scan_tag`; `agda` is
-- `scan_one` without markup frames or inside a splice, which may open
-- markup with `html⟦`. A blank inside a tag is scanned as Agda scans it.
module Markup (n : ℕ) (byte decode-width : ℕ → ℕ)
              (valid unicode-space literal-space lambda-before : ℕ → Bool)
              (width-progress : ∀ p → suc p ≤ n → 1 ≤ decode-width p)
              (width-within : ∀ p → suc p ≤ n → p + decode-width p ≤ n) where

  open Classes using (and; or; not; word; space-flag; control)
  open Branches n byte decode-width valid unicode-space literal-space lambda-before
                width-progress width-within
    using (choose; advance; bump; cycle; next-byte; scan-nested; scan-quoted; scan-one;
           Within; Mono; stay; by-choice; ≤-step′; fst′; snd′; advance-mono;
           advance-progress; bump-mono; bump-progress; cycle-mono; scan-nested-mono;
           nested-progress; scan-quoted-mono; quoted-progress; scan-one-progress;
           scan-one-within; ∸-gap; gap-positive)

  -- `⟧` and `html⟦` in UTF-8.
  closes : ℕ → Bool
  closes q = and (suc (suc q) <ᵇ n)
    (and (byte q == 226) (and (byte (suc q) == 159) (byte (suc (suc q)) == 167)))

  opens : ℕ → Bool
  opens q = and (q + 6 <ᵇ n)
    (and (byte q == 104) (and (byte (q + 1) == 116) (and (byte (q + 2) == 109)
    (and (byte (q + 3) == 108) (and (byte (q + 4) == 226) (and (byte (q + 5) == 159)
    (byte (q + 6) == 166)))))))

  text-byte : ℕ → Bool
  text-byte q = and (q <ᵇ n) (and (not (byte q == 60)) (and (not (byte q == 123)) (not (closes q))))

  tag-delimiter : ℕ → Bool
  tag-delimiter c = or (c == 61) (or (c == 62) (or (c == 47) (or (c == 60)
    (or (c == 123) (or (c == 125) (or (c == 34) (c == 39)))))))

  tag-space : ℕ → Bool
  tag-space q = or (byte q == 32) (or (space-flag (byte q)) (or (byte q == 10)
    (or (byte q == 13) (and (127 <ᵇ byte q) (unicode-space q)))))

  name-byte : ℕ → Bool
  name-byte q = and (q <ᵇ n)
    (or (and (word (byte q)) (not (tag-delimiter (byte q))))
        (and (127 <ᵇ byte q) (and (not (closes q)) (not (unicode-space q)))))

  -- A run that takes one scalar and then every scalar the test admits.
  run : (ℕ → Bool) → ℕ → ℕ
  run t p = cycle n (λ q → q) t advance (advance p)

  open-markup : ℕ → ℕ
  open-markup p = advance (bump (bump (bump (bump p))))

  agda-step : ℕ → ℕ
  agda-step p = choose (opens p) (open-markup p) (scan-one p)

  content-step : ℕ → ℕ
  content-step p =
    choose (byte p == 60) (choose (next-byte p == 47) (bump (bump p)) (bump p))
    (choose (and (byte p == 123) (next-byte p == 45)) (scan-nested 123 45 45 125 p)
    (choose (byte p == 123) (bump p)
    (choose (closes p) (advance p)
    (run text-byte p))))

  tag-step : ℕ → ℕ
  tag-step p =
    choose (tag-space p) (scan-one p)
    (choose (byte p == 62) (bump p)
    (choose (and (byte p == 47) (next-byte p == 62)) (bump (bump p))
    (choose (byte p == 61) (bump p)
    (choose (byte p == 34) (scan-quoted 34 p)
    (choose (and (byte p == 123) (next-byte p == 45)) (scan-nested 123 45 45 125 p)
    (choose (byte p == 123) (bump p)
    (choose (closes p) (advance p)
    (choose (or (tag-delimiter (byte p)) (control (byte p))) (advance p)
    (run name-byte p)))))))))

  markup-step : Mode → ℕ → ℕ
  markup-step agda = agda-step
  markup-step content = content-step
  markup-step tag = tag-step

  ----------------------------------------------------------------------
  -- Every markup branch moves forward within the source

  Moves : ℕ → ℕ → Set
  Moves p q = (suc p ≤ q) ×′ (q ≤ n)

  -- A move followed by steps that stay within the source is a move.
  moves-then : ∀ {p q} g → Mono g → Moves p q → Moves p (g q)
  moves-then g mg (lt ,′ qn) = ≤-trans lt (fst′ (mg _ qn)) ,′ snd′ (mg _ qn)

  advance-moves : ∀ p → suc p ≤ n → Moves p (advance p)
  advance-moves p lt = advance-progress p lt ,′ snd′ (advance-mono p (≤-step′ lt))

  bump-moves : ∀ p → suc p ≤ n → Moves p (bump p)
  bump-moves p lt = bump-progress p lt ,′ snd′ (bump-mono p (≤-step′ lt))

  run-moves : ∀ t p → suc p ≤ n → Moves p (run t p)
  run-moves t p lt =
    moves-then (cycle n (λ q → q) t advance)
      (cycle-mono n (λ q → q) t advance stay (λ q le _ → advance-mono q le))
      (advance-moves p lt)

  nested-moves : ∀ p → suc p ≤ n → Moves p (scan-nested 123 45 45 125 p)
  nested-moves p lt =
    nested-progress 123 45 45 125 p lt ,′ snd′ (scan-nested-mono 123 45 45 125 p (≤-step′ lt))

  quoted-moves : ∀ p → suc p ≤ n → Moves p (scan-quoted 34 p)
  quoted-moves p lt = quoted-progress 34 p lt ,′ snd′ (scan-quoted-mono 34 p (≤-step′ lt))

  scan-one-moves : ∀ p → suc p ≤ n → Moves p (scan-one p)
  scan-one-moves p lt = scan-one-progress p lt ,′ scan-one-within p lt

  twice-moves : ∀ p → suc p ≤ n → Moves p (bump (bump p))
  twice-moves p lt = moves-then bump bump-mono (bump-moves p lt)

  markup-moves : ∀ m p → suc p ≤ n → Moves p (markup-step m p)
  markup-moves agda p lt =
    by-choice R (opens p)
      (λ _ → moves-then advance advance-mono (moves-then bump bump-mono
        (moves-then bump bump-mono (twice-moves p lt))))
      (λ _ → scan-one-moves p lt)
    where
    R = Moves p
  markup-moves content p lt =
    by-choice R (byte p == 60)
      (λ _ → by-choice R (next-byte p == 47) (λ _ → twice-moves p lt) (λ _ → bump-moves p lt)) λ _ →
    by-choice R (and (byte p == 123) (next-byte p == 45)) (λ _ → nested-moves p lt) λ _ →
    by-choice R (byte p == 123) (λ _ → bump-moves p lt) λ _ →
    by-choice R (closes p) (λ _ → advance-moves p lt) λ _ →
    run-moves text-byte p lt
    where
    R = Moves p
  markup-moves tag p lt =
    by-choice R (tag-space p) (λ _ → scan-one-moves p lt) λ _ →
    by-choice R (byte p == 62) (λ _ → bump-moves p lt) λ _ →
    by-choice R (and (byte p == 47) (next-byte p == 62)) (λ _ → twice-moves p lt) λ _ →
    by-choice R (byte p == 61) (λ _ → bump-moves p lt) λ _ →
    by-choice R (byte p == 34) (λ _ → quoted-moves p lt) λ _ →
    by-choice R (and (byte p == 123) (next-byte p == 45)) (λ _ → nested-moves p lt) λ _ →
    by-choice R (byte p == 123) (λ _ → bump-moves p lt) λ _ →
    by-choice R (closes p) (λ _ → advance-moves p lt) λ _ →
    by-choice R (or (tag-delimiter (byte p)) (control (byte p))) (λ _ → advance-moves p lt) λ _ →
    run-moves name-byte p lt
    where
    R = Moves p

  -- The width between consecutive boundaries in each mode.
  markup-width : Mode → ℕ → ℕ
  markup-width m p = markup-step m p ∸ p

  markup-width-positive : ∀ m p → suc p ≤ n → 1 ≤ markup-width m p
  markup-width-positive m p lt = gap-positive (fst′ (markup-moves m p lt))

  markup-width-within : ∀ m p → suc p ≤ n → p + markup-width m p ≤ n
  markup-width-within m p lt =
    ≤-trans (≡-≤′ (∸-gap (≤-step′ (fst′ (markup-moves m p lt))))) (snd′ (markup-moves m p lt))
    where
    ≡-≤′ : ∀ {a c} → a ≡ c → a ≤ c
    ≡-≤′ {a} refl = ≤-refl a

  -- So the scanner with markup tiles every source, whichever frames it
  -- keeps: `kind` reads the scanner from the frames and the position, and
  -- `after` is what a token does to the frames.
  markup-tiles : ∀ {M : Set} (kind : M → ℕ → Mode) (after : M → ℕ → M) (m : M) →
    Tiles 0 n (Moded-loop.scan n (λ s p → markup-width (kind s p) p) after
      (λ s p → markup-width-positive (kind s p) p) (λ s p → markup-width-within (kind s p) p) m)
  markup-tiles kind after m =
    Moded-loop.scan-tiles n (λ s p → markup-width (kind s p) p) after
      (λ s p → markup-width-positive (kind s p) p) (λ s p → markup-width-within (kind s p) p) m

-- Lexing with markup is lossless for every source, every decoder with the
-- contract of `utf8.agda`, and every way of keeping the frames.
markup-lossless : ∀ bs (decode-width : ℕ → ℕ) (valid unicode-space literal-space lambda-before : ℕ → Bool)
  (width-progress : ∀ p → suc p ≤ length bs → 1 ≤ decode-width p)
  (width-within : ∀ p → suc p ≤ length bs → p + decode-width p ≤ length bs)
  {M : Set} (kind : M → ℕ → Mode) (after : M → ℕ → M) (m : M) →
  let open Markup (length bs) (byte-at bs) decode-width valid unicode-space literal-space
                  lambda-before width-progress width-within
        using (markup-width; markup-width-positive; markup-width-within) in
  concat (slices (Moded-loop.scan (length bs) (λ s p → markup-width (kind s p) p) after
    (λ s p → markup-width-positive (kind s p) p) (λ s p → markup-width-within (kind s p) p) m) bs) ≡ bs
markup-lossless bs decode-width valid unicode-space literal-space lambda-before wp ww kind after m =
  tiles-lossless bs
    (Markup.markup-tiles (length bs) (byte-at bs) decode-width valid unicode-space literal-space
      lambda-before wp ww kind after m)
