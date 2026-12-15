{-# OPTIONS --safe --without-K #-}

module sync_utf16 where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import sync using (cong₁; trans₁; sym₁)

------------------------------------------------------------------------
-- UTF-16 range edits on UTF-8 bytes

-- The client holds the document as UTF-16 code units and addresses an edit
-- by line and UTF-16 column. The server holds UTF-8 bytes, decodes them
-- into scalars, converts each position to a byte offset, and splices the
-- bytes. Both views come from one list of scalars: `units` is the client's
-- text and `encode` the server's. A scalar is a line feed, a carriage
-- return, a scalar below U+10000 (one unit), or one above (a surrogate
-- pair). The spellings are abstract byte strings; only their order matters.
-- A line ends at LF, at CR, or at CR followed by LF, which ends one line;
-- the client and the server both split this way.
--
-- The results: the server's byte offset and the client's unit offset name
-- the same scalar boundary; the server refuses exactly the positions whose
-- unit offset falls inside a pair; splicing bytes at the converted offsets
-- encodes the scalar splice; so after any sequence of edits the server
-- holds the UTF-8 of the client's text, which is what a full-document
-- replacement would send.

data Scalar : Set where
  lf cr : Scalar
  bmp : List ℕ → Scalar
  astral : List ℕ → Scalar

data Unit : Set where
  nl ret : Unit
  plain : List ℕ → Unit
  high : List ℕ → Unit
  low : Unit

infixr 5 _⧺_

_⧺_ : ∀ {A : Set} → List A → List A → List A
[] ⧺ ys = ys
(x ∷ xs) ⧺ ys = x ∷ (xs ⧺ ys)

units : List Scalar → List Unit
units [] = []
units (lf ∷ cs) = nl ∷ units cs
units (cr ∷ cs) = ret ∷ units cs
units (bmp s ∷ cs) = plain s ∷ units cs
units (astral s ∷ cs) = high s ∷ low ∷ units cs

encode : List Scalar → List ℕ
encode [] = []
encode (lf ∷ cs) = 10 ∷ encode cs
encode (cr ∷ cs) = 13 ∷ encode cs
encode (bmp s ∷ cs) = s ⧺ encode cs
encode (astral s ∷ cs) = s ⧺ encode cs

mapᴹ : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
mapᴹ f nothing = nothing
mapᴹ f (just x) = just (f x)

-- The UTF-8 of a UTF-16 text, refusing an unpaired surrogate.
mutual
  transcode : List Unit → Maybe (List ℕ)
  transcode [] = just []
  transcode (nl ∷ us) = mapᴹ (10 ∷_) (transcode us)
  transcode (ret ∷ us) = mapᴹ (13 ∷_) (transcode us)
  transcode (plain s ∷ us) = mapᴹ (s ⧺_) (transcode us)
  transcode (high s ∷ us) = paired s us
  transcode (low ∷ us) = nothing

  paired : List ℕ → List Unit → Maybe (List ℕ)
  paired s (low ∷ us) = mapᴹ (s ⧺_) (transcode us)
  paired s _ = nothing

transcode-units : ∀ cs → transcode (units cs) ≡ just (encode cs)
transcode-units [] = refl
transcode-units (lf ∷ cs) rewrite transcode-units cs = refl
transcode-units (cr ∷ cs) rewrite transcode-units cs = refl
transcode-units (bmp s ∷ cs) rewrite transcode-units cs = refl
transcode-units (astral s ∷ cs) rewrite transcode-units cs = refl

-- The client's position: skip lines, then count units, clamping a column
-- past the line's end to that end, before its CR or LF.
ucol : ℕ → List Unit → ℕ
ucol zero us = zero
ucol (suc c) [] = zero
ucol (suc c) (nl ∷ us) = zero
ucol (suc c) (ret ∷ us) = zero
ucol (suc c) (plain s ∷ us) = suc (ucol c us)
ucol (suc c) (high s ∷ us) = suc (ucol c us)
ucol (suc c) (low ∷ us) = suc (ucol c us)

-- After a CR, a following LF belongs to the same line ending, so the next
-- line starts after it.
mutual
  upos : ℕ → ℕ → List Unit → Maybe ℕ
  upos zero c us = just (ucol c us)
  upos (suc l) c [] = nothing
  upos (suc l) c (nl ∷ us) = mapᴹ suc (upos l c us)
  upos (suc l) c (ret ∷ us) = mapᴹ suc (ucr l c us)
  upos (suc l) c (plain s ∷ us) = mapᴹ suc (upos (suc l) c us)
  upos (suc l) c (high s ∷ us) = mapᴹ suc (upos (suc l) c us)
  upos (suc l) c (low ∷ us) = mapᴹ suc (upos (suc l) c us)

  ucr : ℕ → ℕ → List Unit → Maybe ℕ
  ucr l c (nl ∷ us) = mapᴹ suc (upos l c us)
  ucr l c [] = upos l c []
  ucr l c (ret ∷ us) = upos l c (ret ∷ us)
  ucr l c (plain s ∷ us) = upos l c (plain s ∷ us)
  ucr l c (high s ∷ us) = upos l c (high s ∷ us)
  ucr l c (low ∷ us) = upos l c (low ∷ us)

-- The server's position, as a count of scalars: the same walk over decoded
-- scalars, refusing a column between the two units of a pair.
scol : ℕ → List Scalar → Maybe ℕ
scol zero cs = just zero
scol (suc c) [] = just zero
scol (suc c) (lf ∷ cs) = just zero
scol (suc c) (cr ∷ cs) = just zero
scol (suc c) (bmp s ∷ cs) = mapᴹ suc (scol c cs)
scol (suc zero) (astral s ∷ cs) = nothing
scol (suc (suc c)) (astral s ∷ cs) = mapᴹ suc (scol c cs)

mutual
  spos : ℕ → ℕ → List Scalar → Maybe ℕ
  spos zero c cs = scol c cs
  spos (suc l) c [] = nothing
  spos (suc l) c (lf ∷ cs) = mapᴹ suc (spos l c cs)
  spos (suc l) c (cr ∷ cs) = mapᴹ suc (scr l c cs)
  spos (suc l) c (bmp s ∷ cs) = mapᴹ suc (spos (suc l) c cs)
  spos (suc l) c (astral s ∷ cs) = mapᴹ suc (spos (suc l) c cs)

  scr : ℕ → ℕ → List Scalar → Maybe ℕ
  scr l c (lf ∷ cs) = mapᴹ suc (spos l c cs)
  scr l c [] = spos l c []
  scr l c (cr ∷ cs) = spos l c (cr ∷ cs)
  scr l c (bmp s ∷ cs) = spos l c (bmp s ∷ cs)
  scr l c (astral s ∷ cs) = spos l c (astral s ∷ cs)

take : ∀ {A : Set} → ℕ → List A → List A
take zero xs = []
take (suc n) [] = []
take (suc n) (x ∷ xs) = x ∷ take n xs

drop : ∀ {A : Set} → ℕ → List A → List A
drop zero xs = xs
drop (suc n) [] = []
drop (suc n) (x ∷ xs) = drop n xs

size : ∀ {A : Set} → List A → ℕ
size [] = zero
size (x ∷ xs) = suc (size xs)

-- The UTF-16 offset of a scalar boundary.
width : ℕ → List Scalar → ℕ
width k cs = size (units (take k cs))

-- The byte offset of a scalar boundary.
offset : ℕ → List Scalar → ℕ
offset k cs = size (encode (take k cs))

mapᴹ-suc : ∀ {m k} → mapᴹ suc m ≡ just (suc k) → m ≡ just k
mapᴹ-suc {just k} refl = refl

-- A boundary the server finds is the client's position, in units.
scol-agrees : ∀ c cs {k} → scol c cs ≡ just k →
  ucol c (units cs) ≡ width k cs
scol-agrees zero cs refl = refl
scol-agrees (suc c) [] refl = refl
scol-agrees (suc c) (lf ∷ cs) refl = refl
scol-agrees (suc c) (cr ∷ cs) refl = refl
scol-agrees (suc c) (bmp s ∷ cs) found with scol c cs in rest
scol-agrees (suc c) (bmp s ∷ cs) refl | just k =
  cong₁ suc (scol-agrees c cs rest)
scol-agrees (suc (suc c)) (astral s ∷ cs) found with scol c cs in rest
scol-agrees (suc (suc c)) (astral s ∷ cs) refl | just k =
  cong₁ (λ n → suc (suc n)) (scol-agrees c cs rest)

mutual
  position-agrees : ∀ l c cs {k} → spos l c cs ≡ just k →
    upos l c (units cs) ≡ just (width k cs)
  position-agrees zero c cs found = cong₁ just (scol-agrees c cs found)
  position-agrees (suc l) c (lf ∷ cs) found with spos l c cs in rest
  position-agrees (suc l) c (lf ∷ cs) refl | just k
    rewrite position-agrees l c cs rest = refl
  position-agrees (suc l) c (cr ∷ cs) found with scr l c cs in rest
  position-agrees (suc l) c (cr ∷ cs) refl | just k
    rewrite cr-agrees l c cs rest = refl
  position-agrees (suc l) c (bmp s ∷ cs) found with spos (suc l) c cs in rest
  position-agrees (suc l) c (bmp s ∷ cs) refl | just k
    rewrite position-agrees (suc l) c cs rest = refl
  position-agrees (suc l) c (astral s ∷ cs) found
    with spos (suc l) c cs in rest
  position-agrees (suc l) c (astral s ∷ cs) refl | just k
    rewrite position-agrees (suc l) c cs rest = refl

  -- The line after a CR, with or without the LF that completes CRLF.
  cr-agrees : ∀ l c cs {k} → scr l c cs ≡ just k →
    ucr l c (units cs) ≡ just (width k cs)
  cr-agrees l c (lf ∷ cs) found with spos l c cs in rest
  cr-agrees l c (lf ∷ cs) refl | just k
    rewrite position-agrees l c cs rest = refl
  cr-agrees l c [] found = position-agrees l c [] found
  cr-agrees l c (cr ∷ cs) found = position-agrees l c (cr ∷ cs) found
  cr-agrees l c (bmp s ∷ cs) found = position-agrees l c (bmp s ∷ cs) found
  cr-agrees l c (astral s ∷ cs) found =
    position-agrees l c (astral s ∷ cs) found

-- The server refuses a position only for a missing line, or for a column
-- whose unit offset falls between a high and a low surrogate.
data Split : ℕ → List Unit → Set where
  here : ∀ {us} → Split zero (low ∷ us)
  there : ∀ {i u us} → Split i us → Split (suc i) (u ∷ us)

data Refusal (us : List Unit) : Maybe ℕ → Set where
  no-line : Refusal us nothing
  inside-pair : ∀ {i} → Split i us → Refusal us (just i)

refusal-suc : ∀ {u us m} → Refusal us m → Refusal (u ∷ us) (mapᴹ suc m)
refusal-suc no-line = no-line
refusal-suc (inside-pair split) = inside-pair (there split)

scol-refuses : ∀ c cs → scol c cs ≡ nothing →
  Split (ucol c (units cs)) (units cs)
scol-refuses (suc c) (bmp s ∷ cs) refused with scol c cs in rest
... | nothing = there (scol-refuses c cs rest)
scol-refuses (suc zero) (astral s ∷ cs) refl = there here
scol-refuses (suc (suc c)) (astral s ∷ cs) refused with scol c cs in rest
... | nothing = there (there (scol-refuses c cs rest))

mutual
  position-refuses : ∀ l c cs → spos l c cs ≡ nothing →
    Refusal (units cs) (upos l c (units cs))
  position-refuses zero c cs refused = inside-pair (scol-refuses c cs refused)
  position-refuses (suc l) c [] refl = no-line
  position-refuses (suc l) c (lf ∷ cs) refused with spos l c cs in rest
  ... | nothing = refusal-suc (position-refuses l c cs rest)
  position-refuses (suc l) c (cr ∷ cs) refused with scr l c cs in rest
  ... | nothing = refusal-suc (cr-refuses l c cs rest)
  position-refuses (suc l) c (bmp s ∷ cs) refused
    with spos (suc l) c cs in rest
  ... | nothing = refusal-suc (position-refuses (suc l) c cs rest)
  position-refuses (suc l) c (astral s ∷ cs) refused
    with spos (suc l) c cs in rest
  ... | nothing =
    refusal-suc {high s}
      (refusal-suc {low} (position-refuses (suc l) c cs rest))

  cr-refuses : ∀ l c cs → scr l c cs ≡ nothing →
    Refusal (units cs) (ucr l c (units cs))
  cr-refuses l c (lf ∷ cs) refused with spos l c cs in rest
  ... | nothing = refusal-suc (position-refuses l c cs rest)
  cr-refuses l c [] refused = position-refuses l c [] refused
  cr-refuses l c (cr ∷ cs) refused = position-refuses l c (cr ∷ cs) refused
  cr-refuses l c (bmp s ∷ cs) refused =
    position-refuses l c (bmp s ∷ cs) refused
  cr-refuses l c (astral s ∷ cs) refused =
    position-refuses l c (astral s ∷ cs) refused

-- Splicing at scalar boundaries.
splice : ∀ {A : Set} → ℕ → ℕ → List A → List A → List A
splice i j inserted xs = take i xs ⧺ (inserted ⧺ drop j xs)

⧺-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ⧺ ys) ⧺ zs ≡ xs ⧺ (ys ⧺ zs)
⧺-assoc [] ys zs = refl
⧺-assoc (x ∷ xs) ys zs = cong₁ (x ∷_) (⧺-assoc xs ys zs)

encode-⧺ : ∀ xs ys → encode (xs ⧺ ys) ≡ encode xs ⧺ encode ys
encode-⧺ [] ys = refl
encode-⧺ (lf ∷ xs) ys = cong₁ (10 ∷_) (encode-⧺ xs ys)
encode-⧺ (cr ∷ xs) ys = cong₁ (13 ∷_) (encode-⧺ xs ys)
encode-⧺ (bmp s ∷ xs) ys =
  trans₁ (cong₁ (s ⧺_) (encode-⧺ xs ys)) (sym₁ (⧺-assoc s (encode xs) _))
encode-⧺ (astral s ∷ xs) ys =
  trans₁ (cong₁ (s ⧺_) (encode-⧺ xs ys)) (sym₁ (⧺-assoc s (encode xs) _))

units-⧺ : ∀ xs ys → units (xs ⧺ ys) ≡ units xs ⧺ units ys
units-⧺ [] ys = refl
units-⧺ (lf ∷ xs) ys = cong₁ (nl ∷_) (units-⧺ xs ys)
units-⧺ (cr ∷ xs) ys = cong₁ (ret ∷_) (units-⧺ xs ys)
units-⧺ (bmp s ∷ xs) ys = cong₁ (plain s ∷_) (units-⧺ xs ys)
units-⧺ (astral s ∷ xs) ys = cong₁ (λ r → high s ∷ low ∷ r) (units-⧺ xs ys)

take-⧺-drop : ∀ {A : Set} n (xs : List A) → take n xs ⧺ drop n xs ≡ xs
take-⧺-drop zero xs = refl
take-⧺-drop (suc n) [] = refl
take-⧺-drop (suc n) (x ∷ xs) = cong₁ (x ∷_) (take-⧺-drop n xs)

take-size : ∀ {A : Set} (xs ys : List A) → take (size xs) (xs ⧺ ys) ≡ xs
take-size [] ys = refl
take-size (x ∷ xs) ys = cong₁ (x ∷_) (take-size xs ys)

drop-size : ∀ {A : Set} (xs ys : List A) → drop (size xs) (xs ⧺ ys) ≡ ys
drop-size [] ys = refl
drop-size (x ∷ xs) ys = drop-size xs ys

-- A view's prefix and suffix at a boundary, cut at the boundary's offset.
cut : ∀ {B : Set} (view : List Scalar → List B) →
  (∀ xs ys → view (xs ⧺ ys) ≡ view xs ⧺ view ys) → ∀ k cs →
  view cs ≡ view (take k cs) ⧺ view (drop k cs)
cut view homomorphic k cs =
  trans₁ (cong₁ view (sym₁ (take-⧺-drop k cs)))
    (homomorphic (take k cs) (drop k cs))

take-view : ∀ {B : Set} (view : List Scalar → List B) →
  (∀ xs ys → view (xs ⧺ ys) ≡ view xs ⧺ view ys) → ∀ k cs →
  take (size (view (take k cs))) (view cs) ≡ view (take k cs)
take-view view homomorphic k cs =
  trans₁ (cong₁ (take (size (view (take k cs)))) (cut view homomorphic k cs))
    (take-size (view (take k cs)) (view (drop k cs)))

drop-view : ∀ {B : Set} (view : List Scalar → List B) →
  (∀ xs ys → view (xs ⧺ ys) ≡ view xs ⧺ view ys) → ∀ k cs →
  drop (size (view (take k cs))) (view cs) ≡ view (drop k cs)
drop-view view homomorphic k cs =
  trans₁ (cong₁ (drop (size (view (take k cs)))) (cut view homomorphic k cs))
    (drop-size (view (take k cs)) (view (drop k cs)))

splice-view : ∀ {B : Set} (view : List Scalar → List B) →
  (∀ xs ys → view (xs ⧺ ys) ≡ view xs ⧺ view ys) → ∀ i j inserted cs →
  splice (size (view (take i cs))) (size (view (take j cs)))
    (view inserted) (view cs) ≡
  view (splice i j inserted cs)
splice-view view homomorphic i j inserted cs
  rewrite take-view view homomorphic i cs
        | drop-view view homomorphic j cs
        | homomorphic (take i cs) (inserted ⧺ drop j cs)
        | homomorphic inserted (drop j cs) = refl

-- Splicing the server's bytes at the converted byte offsets encodes the
-- scalar splice, and so does splicing the client's units at its offsets.
splice-bytes : ∀ i j inserted cs →
  splice (offset i cs) (offset j cs) (encode inserted) (encode cs) ≡
    encode (splice i j inserted cs)
splice-bytes = splice-view encode encode-⧺

splice-units : ∀ i j inserted cs →
  splice (width i cs) (width j cs) (units inserted) (units cs) ≡
    units (splice i j inserted cs)
splice-units = splice-view units units-⧺

-- An edit replaces the range between two positions with inserted text.
data Edit₂ : Set where
  edit₂ : (l₁ c₁ l₂ c₂ : ℕ) → List Scalar → Edit₂

both : ∀ {A : Set} → Maybe ℕ → Maybe ℕ → (ℕ → ℕ → A) → Maybe A
both (just i) (just j) f = just (f i j)
both _ _ f = nothing

-- The server resolves on its decoded scalars and splices its bytes.
server-bytes : Edit₂ → List Scalar → Maybe (List ℕ)
server-bytes (edit₂ l₁ c₁ l₂ c₂ inserted) cs =
  both (spos l₁ c₁ cs) (spos l₂ c₂ cs)
    (λ i j → splice (offset i cs) (offset j cs) (encode inserted) (encode cs))

-- The scalar view of the same edit.
server : Edit₂ → List Scalar → Maybe (List Scalar)
server (edit₂ l₁ c₁ l₂ c₂ inserted) cs =
  both (spos l₁ c₁ cs) (spos l₂ c₂ cs) (λ i j → splice i j inserted cs)

-- The client splices its units.
client : Edit₂ → List Unit → Maybe (List Unit)
client (edit₂ l₁ c₁ l₂ c₂ inserted) us =
  both (upos l₁ c₁ us) (upos l₂ c₂ us) (λ i j → splice i j (units inserted) us)

server-encodes : ∀ e cs → server-bytes e cs ≡ mapᴹ encode (server e cs)
server-encodes (edit₂ l₁ c₁ l₂ c₂ inserted) cs
  with spos l₁ c₁ cs | spos l₂ c₂ cs
... | just i | just j = cong₁ just (splice-bytes i j inserted cs)
... | just i | nothing = refl
... | nothing | _ = refl

client-agrees : ∀ e cs {cs′} → server e cs ≡ just cs′ →
  client e (units cs) ≡ just (units cs′)
client-agrees (edit₂ l₁ c₁ l₂ c₂ inserted) cs found
  with spos l₁ c₁ cs in first | spos l₂ c₂ cs in last
client-agrees (edit₂ l₁ c₁ l₂ c₂ inserted) cs refl | just i | just j
  rewrite position-agrees l₁ c₁ cs first | position-agrees l₂ c₂ cs last =
  cong₁ just (splice-units i j inserted cs)

-- A sequence of edits, each read against the text the previous one left.
server-run : List Edit₂ → List Scalar → Maybe (List Scalar)
server-run [] cs = just cs
server-run (e ∷ es) cs with server e cs
... | just cs′ = server-run es cs′
... | nothing = nothing

client-run : List Edit₂ → List Unit → Maybe (List Unit)
client-run [] us = just us
client-run (e ∷ es) us with client e us
... | just us′ = client-run es us′
... | nothing = nothing

run-agrees : ∀ es cs {cs′} → server-run es cs ≡ just cs′ →
  client-run es (units cs) ≡ just (units cs′)
run-agrees [] cs refl = refl
run-agrees (e ∷ es) cs found with server e cs in step
run-agrees (e ∷ es) cs found | just next
  rewrite client-agrees e cs step = run-agrees es next found

-- So when the server accepts every edit, the client's text transcodes to
-- the server's bytes: a full replacement would carry exactly those bytes.
incremental-is-full : ∀ es cs {cs′ us} →
  server-run es cs ≡ just cs′ → client-run es (units cs) ≡ just us →
  transcode us ≡ just (encode cs′)
incremental-is-full es cs {cs′} accepted sent
  with trans₁ (sym₁ sent) (run-agrees es cs accepted)
... | refl = transcode-units cs′

_ : spos 1 2 (bmp (65 ∷ []) ∷ lf ∷ astral (240 ∷ 159 ∷ 152 ∷ 128 ∷ []) ∷
      bmp (66 ∷ []) ∷ []) ≡ just 3
_ = refl

_ : spos 2 2 (lf ∷ lf ∷ astral (240 ∷ 159 ∷ 152 ∷ 128 ∷ []) ∷ []) ≡ just 3
_ = refl

_ : spos 0 1 (astral (240 ∷ 159 ∷ 152 ∷ 128 ∷ []) ∷ []) ≡ nothing
_ = refl

-- CRLF ends one line, a lone CR ends a line, and a column past the end of
-- a CRLF line stops before the CR.
_ : spos 1 0 (bmp (65 ∷ []) ∷ cr ∷ lf ∷ bmp (66 ∷ []) ∷ []) ≡ just 3
_ = refl

_ : spos 2 0 (cr ∷ cr ∷ lf ∷ bmp (66 ∷ []) ∷ []) ≡ just 3
_ = refl

_ : spos 0 9 (bmp (65 ∷ []) ∷ cr ∷ lf ∷ []) ≡ just 1
_ = refl

_ : spos 2 0 (bmp (65 ∷ []) ∷ cr ∷ lf ∷ []) ≡ nothing
_ = refl

-- This is a specification proof about a model. Lines end at LF, CR, and
-- CRLF, as the client and `index.agda` split them; malformed bytes, which
-- the index counts as one unit each, are left to the differential test in
-- `sync_utf16_test.ml`. The model assumes the server's decoding of
-- `encode cs` yields `cs`, and it omits reversed ranges, line numbers past
-- the end of the text as the client may count them, the prefix scan for
-- short sources, budgets, and versions. It is not a refinement proof of
-- `Sync.latest_source` or `Index`.
