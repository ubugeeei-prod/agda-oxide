{-# OPTIONS --safe --without-K #-}

module sync where

open import Agda.Builtin.Nat using (zero; suc; _+_)
  renaming (Nat to ℕ; _-_ to _∸_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- A snapshot is a text at a version. A change message carries a version and
-- any number of full texts; only the last text counts, and a message whose
-- version is not newer than the snapshot's is ignored. Texts are modelled by
-- numbers: only their identity matters.

infix 5 _at_

record Snapshot : Set where
  constructor _at_
  field
    text : ℕ
    version : ℕ

open Snapshot using (text; version)

data Change : Set where
  change : (version : ℕ) (texts : List ℕ) → Change

infix 4 _<ᵇ_

_<ᵇ_ : ℕ → ℕ → Bool
m <ᵇ zero = false
zero <ᵇ suc n = true
suc m <ᵇ suc n = m <ᵇ n

-- The text a batch leaves: its last text, or the old one when it is empty.
latest : ℕ → List ℕ → ℕ
latest old [] = old
latest old (t ∷ ts) = latest t ts

accept : Bool → Snapshot → Change → Snapshot
accept true (t at v) (change v′ ts) = latest t ts at v′
accept false s c = s

apply : Snapshot → Change → Snapshot
apply (t at v) (change v′ ts) = accept (v <ᵇ v′) (t at v) (change v′ ts)

run : Snapshot → List Change → Snapshot
run s [] = s
run s (c ∷ cs) = run (apply s c) cs

------------------------------------------------------------------------
-- The last text of a batch wins

infixr 5 _++_

_++_ : List ℕ → List ℕ → List ℕ
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

latest-last : ∀ old ts t → latest old (ts ++ t ∷ []) ≡ t
latest-last old [] t = refl
latest-last old (u ∷ ts) t = latest-last u ts t

------------------------------------------------------------------------
-- Versions never go back

infix 4 _≤_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

<ᵇ⇒≤ : ∀ m n → (m <ᵇ n) ≡ true → m ≤ n
<ᵇ⇒≤ zero (suc n) p = z≤n
<ᵇ⇒≤ (suc m) (suc n) p = s≤s (<ᵇ⇒≤ m n p)

apply-monotone : ∀ s c → version s ≤ version (apply s c)
apply-monotone (t at v) (change v′ ts) with v <ᵇ v′ in newer
... | true = <ᵇ⇒≤ v v′ newer
... | false = ≤-refl v

run-monotone : ∀ s cs → version s ≤ version (run s cs)
run-monotone s [] = ≤-refl (version s)
run-monotone s (c ∷ cs) =
  ≤-trans (apply-monotone s c) (run-monotone (apply s c) cs)

------------------------------------------------------------------------
-- Stale and repeated messages change nothing

-- A message that is not newer leaves the snapshot exactly as it was: an old
-- message that arrives late cannot rewind the text.
stale : ∀ t v v′ ts → (v <ᵇ v′) ≡ false → apply (t at v) (change v′ ts) ≡ t at v
stale t v v′ ts older rewrite older = refl

<ᵇ-irrefl : ∀ n → (n <ᵇ n) ≡ false
<ᵇ-irrefl zero = refl
<ᵇ-irrefl (suc n) = <ᵇ-irrefl n

-- Delivering a message twice is the same as delivering it once.
replay : ∀ s c → apply (apply s c) c ≡ apply s c
replay (t at v) (change v′ ts) with v <ᵇ v′ in newer
... | true rewrite <ᵇ-irrefl v′ = refl
... | false rewrite newer = refl

-- That an unusable change closes the document, and that diagnostics are
-- published for the version they were computed from, are covered by the
-- executable cases.

-- An edit consumes the source produced by the previous event. Range
-- resolution is abstract here and can fail before the batch is committed.
data Edit : Set where
  whole : List ℕ → Edit
  range : (List ℕ → Maybe (List ℕ)) → Edit

edit : Edit → List ℕ → Maybe (List ℕ)
edit (whole text) _ = just text
edit (range resolve) text = resolve text

batch : List ℕ → List Edit → Maybe (List ℕ)
batch text [] = just text
batch text (event ∷ rest) with edit event text
... | just next = batch next rest
... | nothing = nothing

whole-resets : ∀ before replacement rest →
  batch before (whole replacement ∷ rest) ≡ batch replacement rest
whole-resets before replacement rest = refl

range-reads-current : ∀ before next resolve rest →
  resolve before ≡ just next →
  batch before (range resolve ∷ rest) ≡ batch next rest
range-reads-current before next resolve rest ok rewrite ok = refl

failed-range-withholds-batch : ∀ text resolve rest →
  resolve text ≡ nothing → batch text (range resolve ∷ rest) ≡ nothing
failed-range-withholds-batch text resolve rest bad rewrite bad = refl

------------------------------------------------------------------------
-- The replay-budget budget of latest_source

-- latest_source replays at most 4096 changes and charges every ranged edit
-- the bytes of the source it reads and of the source it writes, out of 64 MiB
-- of work. Sources are modelled by their byte lengths. A ranged edit removes
-- `removed` bytes and inserts `added`; `cap` stands for
-- Workspace.source_byte_limit. OCaml's `work - length < 0` is `work <ᵇ length`
-- here, and `added > limit - retained` is `limit <ᵇ retained + added`; the
-- two agree because every quantity is a non-negative length far below
-- max_int. The model checks an out-of-range edit before the budget, while
-- the implementation can report either first; only successful replays are
-- characterized. UTF-16 position resolution, the position index, and the
-- bytes themselves are not modelled.

data Change₁ : Set where
  whole₁ : (length : ℕ) → Change₁
  range₁ : (removed added : ℕ) → Change₁

data Step : Set where
  step-exhausted step-invalid : Step
  stepped : (length work : ℕ) → Step

data Outcome : Set where
  exhausted invalid : Outcome
  done : (length work charged : ℕ) → Outcome

min : ℕ → ℕ → ℕ
min zero n = zero
min (suc m) zero = zero
min (suc m) (suc n) = suc (min m n)

-- apply_range after the work left for reading the source is known.
fits : Bool → (length work : ℕ) → Step
fits true length work = step-exhausted
fits false length work = stepped length (work ∸ length)

resolved : Bool → (cap work length removed added : ℕ) → Step
resolved true cap work length removed added = step-invalid
resolved false cap work length removed added =
  fits (min work cap <ᵇ (length ∸ removed) + added)
    ((length ∸ removed) + added) work

read : Bool → (cap work length removed added : ℕ) → Step
read true cap work length removed added = step-exhausted
read false cap work length removed added =
  resolved (length <ᵇ removed) cap (work ∸ length) length removed added

range-step : (cap work length removed added : ℕ) → Step
range-step cap work length removed added =
  read (work <ᵇ length) cap work length removed added

-- charged counts the bytes read and written by ranged edits so far.
replay-budget : (cap remaining work length charged : ℕ) → List Change₁ → Outcome
replay-budget cap remaining work length charged [] = done length work charged
replay-budget cap zero work length charged (c ∷ cs) = exhausted
replay-budget cap (suc r) work length charged (whole₁ next ∷ cs) =
  replay-budget cap r work next charged cs
replay-budget cap (suc r) work length charged (range₁ removed added ∷ cs)
  with range-step cap work length removed added
... | step-exhausted = exhausted
... | step-invalid = invalid
... | stepped next left = replay-budget cap r left next (charged + (length + next)) cs

------------------------------------------------------------------------
-- Arithmetic

cong₁ : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong₁ f refl = refl

trans₁ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans₁ refl q = q

sym₁ : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym₁ refl = refl

+-assoc : ∀ l m n → (l + m) + n ≡ l + (m + n)
+-assoc zero m n = refl
+-assoc (suc l) m n = cong₁ suc (+-assoc l m n)

<ᵇ-false : ∀ m n → (m <ᵇ n) ≡ false → n ≤ m
<ᵇ-false m zero p = z≤n
<ᵇ-false (suc m) (suc n) p = s≤s (<ᵇ-false m n p)

∸-+ : ∀ {m n} → m ≤ n → m + (n ∸ m) ≡ n
∸-+ {n = n} z≤n = refl
∸-+ (s≤s p) = cong₁ suc (∸-+ p)

min-left : ∀ {k} m n → k ≤ min m n → k ≤ m
min-left zero n z≤n = z≤n
min-left (suc m) zero z≤n = z≤n
min-left (suc m) (suc n) z≤n = z≤n
min-left (suc m) (suc n) (s≤s p) = s≤s (min-left m n p)

min-right : ∀ {k} m n → k ≤ min m n → k ≤ n
min-right zero n z≤n = z≤n
min-right (suc m) zero z≤n = z≤n
min-right (suc m) (suc n) z≤n = z≤n
min-right (suc m) (suc n) (s≤s p) = s≤s (min-right m n p)

------------------------------------------------------------------------
-- One ranged edit

-- A ranged edit that succeeds writes a source within the byte limit, and
-- the bytes it reads and writes plus the work left equal the work it had.

fits-capped : ∀ b cap work length {l w} →
  (min work cap <ᵇ length) ≡ b → fits b length work ≡ stepped l w → l ≤ cap
fits-capped false cap work length p refl =
  min-right work cap (<ᵇ-false (min work cap) length p)

fits-charge : ∀ b cap work length {l w} →
  (min work cap <ᵇ length) ≡ b → fits b length work ≡ stepped l w →
  l + w ≡ work
fits-charge false cap work length p refl =
  ∸-+ (min-left work cap (<ᵇ-false (min work cap) length p))

resolved-capped : ∀ b cap work length removed added {l w} →
  resolved b cap work length removed added ≡ stepped l w → l ≤ cap
resolved-capped false cap work length removed added =
  fits-capped (min work cap <ᵇ (length ∸ removed) + added) cap work
    ((length ∸ removed) + added) refl

resolved-charge : ∀ b cap work length removed added {l w} →
  resolved b cap work length removed added ≡ stepped l w → l + w ≡ work
resolved-charge false cap work length removed added =
  fits-charge (min work cap <ᵇ (length ∸ removed) + added) cap work
    ((length ∸ removed) + added) refl

read-capped : ∀ b cap work length removed added {l w} →
  read b cap work length removed added ≡ stepped l w → l ≤ cap
read-capped false cap work length removed added =
  resolved-capped (length <ᵇ removed) cap (work ∸ length) length removed added

read-charge : ∀ b cap work length removed added {l w} →
  (work <ᵇ length) ≡ b →
  read b cap work length removed added ≡ stepped l w → length + (l + w) ≡ work
read-charge false cap work length removed added p ok =
  trans₁
    (cong₁ (length +_)
      (resolved-charge (length <ᵇ removed) cap (work ∸ length) length removed
        added ok))
    (∸-+ (<ᵇ-false work length p))

range-capped : ∀ cap work length removed added {l w} →
  range-step cap work length removed added ≡ stepped l w → l ≤ cap
range-capped cap work length removed added =
  read-capped (work <ᵇ length) cap work length removed added

range-charge : ∀ cap work length removed added {l w} →
  range-step cap work length removed added ≡ stepped l w →
  (length + l) + w ≡ work
range-charge cap work length removed added {l} {w} ok =
  trans₁ (+-assoc length l w)
    (read-charge (work <ᵇ length) cap work length removed added refl ok)

------------------------------------------------------------------------
-- The whole replay-budget

-- A replay-budget that succeeds charged exactly the work it consumed, so the bytes
-- read and written by all its ranged edits stay within the 64 MiB budget.
replay-charge : ∀ cap r work length charged cs {l w c} →
  replay-budget cap r work length charged cs ≡ done l w c → c + w ≡ charged + work
replay-charge cap r work length charged [] refl = refl
replay-charge cap (suc r) work length charged (whole₁ next ∷ cs) ok =
  replay-charge cap r work next charged cs ok
replay-charge cap (suc r) work length charged (range₁ removed added ∷ cs) ok
  with range-step cap work length removed added in step
... | stepped next left =
  trans₁ (replay-charge cap r left next (charged + (length + next)) cs ok)
    (trans₁ (+-assoc charged (length + next) left)
      (cong₁ (charged +_)
        (range-charge cap work length removed added step)))

length₁ : List Change₁ → ℕ
length₁ [] = zero
length₁ (c ∷ cs) = suc (length₁ cs)

-- A replay-budget that succeeds read no more changes than it was allowed.
replay-count : ∀ cap r work length charged cs {l w c} →
  replay-budget cap r work length charged cs ≡ done l w c → length₁ cs ≤ r
replay-count cap r work length charged [] ok = z≤n
replay-count cap (suc r) work length charged (whole₁ next ∷ cs) ok =
  s≤s (replay-count cap r work next charged cs ok)
replay-count cap (suc r) work length charged (range₁ removed added ∷ cs) ok
  with range-step cap work length removed added
... | stepped next left =
  s≤s (replay-count cap r left next (charged + (length + next)) cs ok)

-- From latest_source's starting point, the charged bytes never exceed the
-- budget.
within-budget : ∀ cap budget length cs {l w c} →
  replay-budget cap 4096 budget length zero cs ≡ done l w c → c + w ≡ budget
within-budget cap budget length cs ok =
  replay-charge cap 4096 budget length zero cs ok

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
-- `sync_test.ml`. The model assumes the server's decoding of
-- `encode cs` yields `cs`, and it omits reversed ranges, line numbers past
-- the end of the text as the client may count them, the prefix scan for
-- short sources, budgets, and versions. It is not a refinement proof of
-- `Sync.latest_source` or `Index`.
