{-# OPTIONS --safe --without-K #-}

module token_dump where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)
open import dump_rows using
  (if_then_else_; _++_; quote-bytes; read-body; cong; trans; length; read-quoted; _×_; _,_; Octets; []; _∷_)

------------------------------------------------------------------------
-- The tree section reads back as the source

-- The lexer cuts a source into tokens whose lengths sum to the source
-- length (`lex.agda`, `Scan.sum-lex`), and `Lex.tree` makes one leaf per
-- token under the root. The tree section prints one row per leaf: a label
-- naming the tree kind, the lexer kind, and the half-open range, then the
-- bytes of that range quoted, then a newline. The label sees the token's
-- index, start, and length; the start is the running sum of the earlier
-- lengths, the offset a red view computes (`tree.agda`, `child-offset`).
--
-- A reader that skips each label up to its first `"`, reads the quoted
-- bytes, and expects a newline gets the whole source back, for every
-- partition and every labelling that writes no `"`. This is the check the
-- corpus conformance test (`.x/fixtures/lossless_corpus_test.ml`) runs on
-- each pinned corpus file and malformed variant.

take : ℕ → List ℕ → List ℕ
take zero bytes = []
take (suc n) [] = []
take (suc n) (byte ∷ bytes) = byte ∷ take n bytes

drop : ℕ → List ℕ → List ℕ
drop zero bytes = bytes
drop (suc n) [] = []
drop (suc n) (byte ∷ bytes) = drop n bytes

sum : List ℕ → ℕ
sum [] = zero
sum (n ∷ ns) = n + sum ns

data QuoteFree : List ℕ → Set where
  [] : QuoteFree []
  _∷_ : ∀ {code codes} → (code == 34) ≡ false → QuoteFree codes →
    QuoteFree (code ∷ codes)

-- The tree section of the leaves cut by the lengths, each row followed by
-- the rest of the section.
section : (ℕ → ℕ → ℕ → List ℕ) → (index start : ℕ) → List ℕ → List ℕ →
  List ℕ
section label index start [] bytes = []
section label index start (n ∷ ns) bytes =
  label index start n ++
    (34 ∷ (quote-bytes (take n bytes) ++
      (34 ∷ 10 ∷ section label (suc index) (start + n) ns (drop n bytes))))

skip : List ℕ → Maybe (List ℕ)
skip [] = nothing
skip (code ∷ codes) = if code == 34 then just codes else skip codes

line-end : Maybe (List ℕ × List ℕ) → Maybe (List ℕ × List ℕ)
line-end (just (bytes , code ∷ rest)) =
  if code == 10 then just (bytes , rest) else nothing
line-end _ = nothing

append : List ℕ → Maybe (List ℕ) → Maybe (List ℕ)
append bytes nothing = nothing
append bytes (just rest) = just (bytes ++ rest)

-- Read rows until the input ends, with fuel for the number of rows. The
-- quoted bytes are read with the remaining input's length as fuel.
mutual
  read-rows : ℕ → List ℕ → Maybe (List ℕ)
  read-rows fuel [] = just []
  read-rows zero (code ∷ codes) = nothing
  read-rows (suc fuel) (code ∷ codes) = read-row fuel (skip (code ∷ codes))

  read-row : ℕ → Maybe (List ℕ) → Maybe (List ℕ)
  read-row fuel nothing = nothing
  read-row fuel (just after) =
    continue fuel (line-end (read-body (length after) after))

  continue : ℕ → Maybe (List ℕ × List ℕ) → Maybe (List ℕ)
  continue fuel nothing = nothing
  continue fuel (just (bytes , rest)) = append bytes (read-rows fuel rest)

skip-label : ∀ {label} rest → QuoteFree label →
  skip (label ++ (34 ∷ rest)) ≡ just rest
skip-label rest [] = refl
skip-label {code ∷ codes} rest (plain ∷ label) rewrite plain =
  skip-label rest label

enter : ∀ fuel label rest →
  read-rows (suc fuel) (label ++ (34 ∷ rest)) ≡
    read-row fuel (skip (label ++ (34 ∷ rest)))
enter fuel [] rest = refl
enter fuel (code ∷ codes) rest = refl

-- One row reads back as its token's bytes, before the rows after it.
row-reads-back : ∀ fuel label bytes rest → QuoteFree label → Octets bytes →
  read-rows (suc fuel)
    (label ++ (34 ∷ (quote-bytes bytes ++ (34 ∷ 10 ∷ rest)))) ≡
  append bytes (read-rows fuel rest)
row-reads-back fuel label bytes rest plain octets
  rewrite enter fuel label (quote-bytes bytes ++ (34 ∷ 10 ∷ rest))
        | skip-label (quote-bytes bytes ++ (34 ∷ 10 ∷ rest)) plain
        | read-quoted bytes (10 ∷ rest) octets = refl

take-octets : ∀ n {bytes} → Octets bytes → Octets (take n bytes)
take-octets zero octets = []
take-octets (suc n) [] = []
take-octets (suc n) (below ∷ octets) = below ∷ take-octets n octets

drop-octets : ∀ n {bytes} → Octets bytes → Octets (drop n bytes)
drop-octets zero octets = octets
drop-octets (suc n) [] = []
drop-octets (suc n) (below ∷ octets) = drop-octets n octets

take-++-drop : ∀ n bytes → take n bytes ++ drop n bytes ≡ bytes
take-++-drop zero bytes = refl
take-++-drop (suc n) [] = refl
take-++-drop (suc n) (byte ∷ bytes) = cong (byte ∷_) (take-++-drop n bytes)

suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-injective refl = refl

drop-length : ∀ n bytes {m} → n + m ≡ length bytes → m ≡ length (drop n bytes)
drop-length zero bytes covered = covered
drop-length (suc n) (byte ∷ bytes) covered =
  drop-length n bytes (suc-injective covered)

-- The tree section of any source cut by the lexer's lengths reads back as
-- that source, whatever quote-free labels the rows carry.
section-reads-back : ∀ label index start ns bytes →
  (∀ i s n → QuoteFree (label i s n)) →
  sum ns ≡ length bytes → Octets bytes →
  read-rows (length ns) (section label index start ns bytes) ≡ just bytes
section-reads-back label index start [] [] plain covered octets = refl
section-reads-back label index start (n ∷ ns) bytes plain covered octets =
  trans
    (row-reads-back (length ns) (label index start n) (take n bytes)
      (section label (suc index) (start + n) ns (drop n bytes))
      (plain index start n) (take-octets n octets))
    (trans
      (cong (append (take n bytes))
        (section-reads-back label (suc index) (start + n) ns (drop n bytes)
          plain (drop-length n bytes covered) (drop-octets n octets)))
      (cong just (take-++-drop n bytes)))

_ : read-rows 2
      (section (λ _ _ _ → 116 ∷ []) 0 0 (1 ∷ 2 ∷ []) (34 ∷ 10 ∷ 255 ∷ []))
    ≡ just (34 ∷ 10 ∷ 255 ∷ [])
_ = refl

-- The model covers the leaf rows of the tree section with abstract labels.
-- It does not model the root row, the indentation and range spellings
-- inside the labels, the concrete section, or the output budget, and it
-- does not show that `Lossless_dump.render_tokens` prints these rows. The
-- conformance test checks that printing on the corpus; neither is a
-- refinement proof.
