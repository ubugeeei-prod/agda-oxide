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
