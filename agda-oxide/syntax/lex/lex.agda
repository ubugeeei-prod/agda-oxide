{-# OPTIONS --safe --without-K #-}

module lex where

open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The lexer stores a length for every token and no text: a spelling is cut
-- from the source when it is asked for. So the token lengths alone must
-- account for every byte, whatever the bytes are.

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
-- below admits lookahead and UTF-8 widths. Neither models token kinds, keywords, line and column positions, UTF-8
-- decoding, diagnostics, or the token storage and budgets of the scanner,
-- and it does not show that the OxCaml lexer follows such a rule. It is not
-- a refinement proof.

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
-- `emit` stores `start` and `tokens.position - start`. So a token is always
-- the range between two consecutive positions of the loop. Every branch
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
