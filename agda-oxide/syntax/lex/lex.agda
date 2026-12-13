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

-- This model decides byte by byte from a state. It does not model
-- lookahead, token kinds, keywords, line and column positions, UTF-8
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
