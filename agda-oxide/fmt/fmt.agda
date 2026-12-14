{-# OPTIONS --safe --without-K #-}

module fmt where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The initial format removes spaces and tabs that run up to a line end or to
-- the end of the source, and closes a non-empty result with a line end. The
-- source is modelled as the three kinds of byte these rules can tell apart.

infix 9 ‵_

data Char : Set where
  ␣ : Char       -- an ASCII space or tab outside comments, literals, and goals
  ↵ : Char       -- a line end, in whatever spelling the source uses
  ‵_ : ℕ → Char  -- any other byte, including every byte of an opaque token

infixr 5 _◂_

-- Put one byte in front of a rest that is already formatted.
_◂_ : Char → List Char → List Char
␣ ◂ [] = []                -- a blank before the end of the source
␣ ◂ (↵ ∷ cs) = ↵ ∷ cs      -- a blank before a line end
␣ ◂ (␣ ∷ cs) = ␣ ∷ ␣ ∷ cs
␣ ◂ (‵ n ∷ cs) = ␣ ∷ ‵ n ∷ cs
↵ ◂ cs = ↵ ∷ cs
‵ n ◂ [] = ‵ n ∷ ↵ ∷ []    -- the last retained byte is not a line end
‵ n ◂ (c ∷ cs) = ‵ n ∷ c ∷ cs

fmt : List Char → List Char
fmt [] = []
fmt (c ∷ cs) = c ◂ fmt cs

_ : fmt (‵ 1 ∷ ␣ ∷ ␣ ∷ ↵ ∷ []) ≡ ‵ 1 ∷ ↵ ∷ []
_ = refl

_ : fmt (␣ ∷ ‵ 1 ∷ ↵ ∷ ␣ ∷ ␣ ∷ []) ≡ ␣ ∷ ‵ 1 ∷ ↵ ∷ []
_ = refl

_ : fmt (‵ 1 ∷ ␣ ∷ ‵ 2 ∷ []) ≡ ‵ 1 ∷ ␣ ∷ ‵ 2 ∷ ↵ ∷ []
_ = refl

_ : fmt (␣ ∷ ␣ ∷ []) ≡ []
_ = refl

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

------------------------------------------------------------------------
-- Formatted text is canonical, and canonical text is a fixed point

-- No blank stands before a line end or before the end, and a non-empty text
-- ends with a line end.
data Canonical : List Char → Set where
  [] : Canonical []
  ↵∷_ : ∀ {cs} → Canonical cs → Canonical (↵ ∷ cs)
  ‵∷_ : ∀ {n c cs} → Canonical (c ∷ cs) → Canonical (‵ n ∷ c ∷ cs)
  ␣␣∷_ : ∀ {cs} → Canonical (␣ ∷ cs) → Canonical (␣ ∷ ␣ ∷ cs)
  ␣‵∷_ : ∀ {n cs} → Canonical (‵ n ∷ cs) → Canonical (␣ ∷ ‵ n ∷ cs)

◂-Canonical : ∀ c {cs} → Canonical cs → Canonical (c ◂ cs)
◂-Canonical ␣ {[]} p = []
◂-Canonical ␣ {↵ ∷ cs} p = p
◂-Canonical ␣ {␣ ∷ cs} p = ␣␣∷ p
◂-Canonical ␣ {‵ n ∷ cs} p = ␣‵∷ p
◂-Canonical ↵ p = ↵∷ p
◂-Canonical (‵ n) {[]} p = ‵∷ (↵∷ [])
◂-Canonical (‵ n) {c ∷ cs} p = ‵∷ p

-- Whatever the input, the output needs no further formatting.
fmt-Canonical : ∀ cs → Canonical (fmt cs)
fmt-Canonical [] = []
fmt-Canonical (c ∷ cs) = ◂-Canonical c (fmt-Canonical cs)

-- Canonical input comes back unchanged, so the implementation may return the
-- original string when it plans no edit.
Canonical⇒fixed : ∀ {cs} → Canonical cs → fmt cs ≡ cs
Canonical⇒fixed [] = refl
Canonical⇒fixed (↵∷ p) = cong (_∷_ ↵) (Canonical⇒fixed p)
Canonical⇒fixed (‵∷_ {n} p) = cong (_◂_ (‵ n)) (Canonical⇒fixed p)
Canonical⇒fixed (␣␣∷ p) = cong (_◂_ ␣) (Canonical⇒fixed p)
Canonical⇒fixed (␣‵∷ p) = cong (_◂_ ␣) (Canonical⇒fixed p)

-- Formatting twice equals formatting once.
fmt-idem : ∀ cs → fmt (fmt cs) ≡ fmt cs
fmt-idem cs = Canonical⇒fixed (fmt-Canonical cs)

-- Conversely, only canonical text is left alone: `fmt --check` and the style
-- rules of lint, which pass when no edit is planned, accept exactly it.
fixed⇒Canonical : ∀ cs → fmt cs ≡ cs → Canonical cs
fixed⇒Canonical cs p = subst Canonical p (fmt-Canonical cs)

------------------------------------------------------------------------
-- Only trivia changes

infix 4 _⇝_
infixr 5 _∷_
infix 6 -␣_

-- cs ⇝ ds: ds is cs with some blanks deleted and at most one line end added
-- at the very end. Every other byte stays, in place and in order.
data _⇝_ : List Char → List Char → Set where
  [] : [] ⇝ []
  +↵ : [] ⇝ ↵ ∷ []
  _∷_ : ∀ c {cs ds} → cs ⇝ ds → c ∷ cs ⇝ c ∷ ds
  -␣_ : ∀ {cs ds} → cs ⇝ ds → ␣ ∷ cs ⇝ ds

+↵-end : ∀ {cs} → cs ⇝ [] → cs ⇝ ↵ ∷ []
+↵-end [] = +↵
+↵-end (-␣ p) = -␣ (+↵-end p)

◂-⇝ : ∀ c {cs} ds → cs ⇝ ds → c ∷ cs ⇝ c ◂ ds
◂-⇝ ␣ [] p = -␣ p
◂-⇝ ␣ (↵ ∷ ds) p = -␣ p
◂-⇝ ␣ (␣ ∷ ds) p = ␣ ∷ p
◂-⇝ ␣ (‵ n ∷ ds) p = ␣ ∷ p
◂-⇝ ↵ ds p = ↵ ∷ p
◂-⇝ (‵ n) [] p = ‵ n ∷ +↵-end p
◂-⇝ (‵ n) (d ∷ ds) p = ‵ n ∷ p

-- The format edits nothing but trailing blanks and the final line end: no
-- line is joined or split, and indentation and inner spacing are kept.
fmt-⇝ : ∀ cs → cs ⇝ fmt cs
fmt-⇝ [] = []
fmt-⇝ (c ∷ cs) = ◂-⇝ c (fmt cs) (fmt-⇝ cs)

-- The bytes that are neither blanks nor line ends, in source order.
ink : List Char → List ℕ
ink [] = []
ink (␣ ∷ cs) = ink cs
ink (↵ ∷ cs) = ink cs
ink (‵ n ∷ cs) = n ∷ ink cs

⇝-ink : ∀ {cs ds} → cs ⇝ ds → ink ds ≡ ink cs
⇝-ink [] = refl
⇝-ink +↵ = refl
⇝-ink (␣ ∷ p) = ⇝-ink p
⇝-ink (↵ ∷ p) = ⇝-ink p
⇝-ink (‵ n ∷ p) rewrite ⇝-ink p = refl
⇝-ink (-␣ p) = ⇝-ink p

-- In particular no significant byte is added, dropped, reordered, or
-- rewritten: names, literals, comments, and goal contents survive exactly.
fmt-ink : ∀ cs → ink (fmt cs) ≡ ink cs
fmt-ink cs = ⇝-ink (fmt-⇝ cs)

------------------------------------------------------------------------
-- The output is bounded

infix 4 _≤_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

m≤n⇒m≤1+n : ∀ {m n} → m ≤ n → m ≤ suc n
m≤n⇒m≤1+n z≤n = z≤n
m≤n⇒m≤1+n (s≤s p) = s≤s (m≤n⇒m≤1+n p)

length : List Char → ℕ
length [] = zero
length (c ∷ cs) = suc (length cs)

◂-length : ∀ c cs {n} → length cs ≤ suc n → length (c ◂ cs) ≤ suc (suc n)
◂-length ␣ [] p = z≤n
◂-length ␣ (↵ ∷ cs) p = m≤n⇒m≤1+n p
◂-length ␣ (␣ ∷ cs) p = s≤s p
◂-length ␣ (‵ n ∷ cs) p = s≤s p
◂-length ↵ cs p = s≤s p
◂-length (‵ n) [] p = s≤s (s≤s z≤n)
◂-length (‵ n) (c ∷ cs) p = s≤s p

-- The result is at most one byte longer than the source: the single added
-- line end. The forward build pass relies on exactly this limit.
fmt-length : ∀ cs → length (fmt cs) ≤ suc (length cs)
fmt-length [] = z≤n
fmt-length (c ∷ cs) = ◂-length c (fmt cs) (fmt-length cs)

------------------------------------------------------------------------
-- Markup indentation

-- Under `--html-syntax`, the formatter also indents markup. A markup source
-- is modelled as its lines. A markup line carries the level that the
-- structure before it gives it: the elements open around it. A kept line lies
-- inside a splice or a comment, and the formatter leaves it alone.

data Line : Set where
  markup : ℕ → List Char → Line
  kept : List Char → Line

infixr 5 _++_

_++_ : List Char → List Char → List Char
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- A line without its leading blanks.
strip : List Char → List Char
strip (␣ ∷ cs) = strip cs
strip cs = cs

-- The blanks of an indentation of n columns.
spaces : ℕ → List Char
spaces zero = []
spaces (suc n) = ␣ ∷ spaces n

ink-app : List ℕ → List ℕ → List ℕ
ink-app [] ys = ys
ink-app (x ∷ xs) ys = x ∷ ink-app xs ys

-- A line without its trailing blanks, folded as `fmt` folds.
infixr 5 _⊲_

_⊲_ : Char → List Char → List Char
␣ ⊲ [] = []
c ⊲ cs = c ∷ cs

trim-end : List Char → List Char
trim-end [] = []
trim-end (c ∷ cs) = c ⊲ trim-end cs

-- A line that does not end with a blank.
data Trimmed : List Char → Set where
  [] : Trimmed []
  ↵∷_ : ∀ {cs} → Trimmed cs → Trimmed (↵ ∷ cs)
  ‵∷_ : ∀ {n cs} → Trimmed cs → Trimmed (‵ n ∷ cs)
  ␣∷_ : ∀ {c cs} → Trimmed (c ∷ cs) → Trimmed (␣ ∷ c ∷ cs)

⊲-Trimmed : ∀ c {cs} → Trimmed cs → Trimmed (c ⊲ cs)
⊲-Trimmed ␣ {[]} p = []
⊲-Trimmed ␣ {d ∷ ds} p = ␣∷ p
⊲-Trimmed ↵ p = ↵∷ p
⊲-Trimmed (‵ n) p = ‵∷ p

trim-Trimmed : ∀ cs → Trimmed (trim-end cs)
trim-Trimmed [] = []
trim-Trimmed (c ∷ cs) = ⊲-Trimmed c (trim-Trimmed cs)

Trimmed⇒fixed : ∀ {cs} → Trimmed cs → trim-end cs ≡ cs
Trimmed⇒fixed [] = refl
Trimmed⇒fixed (↵∷ p) = cong (λ r → ↵ ∷ r) (Trimmed⇒fixed p)
Trimmed⇒fixed (‵∷_ {n} p) = cong (λ r → ‵ n ∷ r) (Trimmed⇒fixed p)
Trimmed⇒fixed (␣∷_ {c} {cs} p) = cong (_⊲_ ␣) (Trimmed⇒fixed p)

-- Removing trailing blanks twice equals removing them once. JSX removes the
-- trailing blanks of every line that a line break ends, so the formatter
-- may remove them first without changing what a text reads as.
trim-end-idem : ∀ cs → trim-end (trim-end cs) ≡ trim-end cs
trim-end-idem cs = Trimmed⇒fixed (trim-Trimmed cs)

module Indent (columns : ℕ → ℕ) where

  -- A markup line starts with the indentation of its level; a kept line is
  -- unchanged.
  indent : Line → Line
  indent (markup d cs) = markup d (spaces (columns d) ++ strip cs)
  indent (kept cs) = kept cs

  reindent : List Line → List Line
  reindent [] = []
  reindent (l ∷ ls) = indent l ∷ reindent ls

  strip-strip : ∀ cs → strip (strip cs) ≡ strip cs
  strip-strip [] = refl
  strip-strip (␣ ∷ cs) = strip-strip cs
  strip-strip (↵ ∷ cs) = refl
  strip-strip (‵ n ∷ cs) = refl

  strip-spaces : ∀ n cs → strip (spaces n ++ cs) ≡ strip cs
  strip-spaces zero cs = refl
  strip-spaces (suc n) cs = strip-spaces n cs

  indent-idem : ∀ l → indent (indent l) ≡ indent l
  indent-idem (markup d cs) =
    cong (λ r → markup d (spaces (columns d) ++ r))
      (trans′ (strip-spaces (columns d) (strip cs)) (strip-strip cs))
    where
    trans′ : ∀ {x y z : List Char} → x ≡ y → y ≡ z → x ≡ z
    trans′ refl q = q
  indent-idem (kept cs) = refl

  -- Indenting twice equals indenting once, as long as the levels stay the
  -- same. They do, because the structure is in the ink, which `indent` keeps.
  reindent-idem : ∀ ls → reindent (reindent ls) ≡ reindent ls
  reindent-idem [] = refl
  reindent-idem (l ∷ ls) rewrite indent-idem l | reindent-idem ls = refl

  ink-++ : ∀ xs ys → ink (xs ++ ys) ≡ ink-app (ink xs) (ink ys)
  ink-++ [] ys = refl
  ink-++ (␣ ∷ xs) ys = ink-++ xs ys
  ink-++ (↵ ∷ xs) ys = ink-++ xs ys
  ink-++ (‵ n ∷ xs) ys = cong (λ r → n ∷ r) (ink-++ xs ys)

  ink-spaces : ∀ n → ink (spaces n) ≡ []
  ink-spaces zero = refl
  ink-spaces (suc n) = ink-spaces n

  ink-strip : ∀ cs → ink (strip cs) ≡ ink cs
  ink-strip [] = refl
  ink-strip (␣ ∷ cs) = ink-strip cs
  ink-strip (↵ ∷ cs) = refl
  ink-strip (‵ n ∷ cs) = refl

  line-ink : Line → List ℕ
  line-ink (markup d cs) = ink cs
  line-ink (kept cs) = ink cs

  -- Indentation changes blanks only: every line keeps its ink, and kept
  -- lines keep every byte.
  indent-ink : ∀ l → line-ink (indent l) ≡ line-ink l
  indent-ink (markup d cs)
    rewrite ink-++ (spaces (columns d)) (strip cs) | ink-spaces (columns d) =
    ink-strip cs
  indent-ink (kept cs) = refl

  ------------------------------------------------------------------------
  -- JSX text keeps its meaning

  -- JSX reads a text that spans lines by dropping the leading blanks of
  -- every line but the first, and then (`finish`) the trailing blanks of
  -- every line but the last and the lines left empty. Indentation changes
  -- only the leading blanks of later lines, so the reading is the same.
  module Text (finish : List (List Char) → List (List Char)) where

    strips : List (List Char) → List (List Char)
    strips [] = []
    strips (l ∷ ls) = strip l ∷ strips ls

    jsx : List (List Char) → List (List Char)
    jsx [] = finish []
    jsx (l ∷ ls) = finish (l ∷ strips ls)

    respace : ℕ → List (List Char) → List (List Char)
    respace n [] = []
    respace n (l ∷ ls) = (spaces n ++ strip l) ∷ respace n ls

    strips-respace : ∀ n ls → strips (respace n ls) ≡ strips ls
    strips-respace n [] = refl
    strips-respace n (l ∷ ls)
      rewrite strip-spaces n (strip l) | strip-strip l | strips-respace n ls = refl

    jsx-respace : ∀ n l ls → jsx (l ∷ respace n ls) ≡ jsx (l ∷ ls)
    jsx-respace n l ls = cong (λ r → finish (l ∷ r)) (strips-respace n ls)

-- The markup section models the indentation rule on lines that carry their
-- levels. It does not prove that the OxCaml formatter computes those levels
-- from the tokens, or that it splits a text at its line breaks this way.
--
-- This is a model of the two rules on classified bytes. It does not prove that
-- the lexer classifies bytes this way, that rendering the planned edits in one
-- forward pass equals this right-to-left fold, or that the edit budget and
-- malformed input are handled. It is not a refinement proof of the OxCaml code;
-- that formatted programs still check is covered by the executable cases.
