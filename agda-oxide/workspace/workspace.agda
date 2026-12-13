{-# OPTIONS --safe --without-K #-}

module workspace where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A document is a versioned snapshot of source text plus cached results. Two
-- things keep it honest: versions only move forward, and a cached result is
-- reused only for the revision of the text it was computed from.

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

infix 3 ¬_

¬_ : Set → Set
¬ A = A → ⊥

infix 4 _≤_ _<_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero} = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

m≤n⇒m≤1+n : ∀ {m n} → m ≤ n → m ≤ suc n
m≤n⇒m≤1+n z≤n = z≤n
m≤n⇒m≤1+n (s≤s p) = s≤s (m≤n⇒m≤1+n p)

<⇒≤ : ∀ {m n} → m < n → m ≤ n
<⇒≤ (s≤s p) = m≤n⇒m≤1+n p

-- A version is never newer than itself: resubmitting it is stale.
<-irrefl : ∀ {n} → ¬ (n < n)
<-irrefl (s≤s p) = <-irrefl p

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

-- Every incoming version is either newer than the current one or stale.
<-≤-connex : ∀ m n → (m < n) ⊎ (n ≤ m)
<-≤-connex m zero = inj₂ z≤n
<-≤-connex zero (suc n) = inj₁ (s≤s z≤n)
<-≤-connex (suc m) (suc n) with <-≤-connex m n
... | inj₁ m<n = inj₁ (s≤s m<n)
... | inj₂ n≤m = inj₂ (s≤s n≤m)

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

------------------------------------------------------------------------
-- Versions only move forward

record Snapshot : Set where
  constructor snapshot
  field
    text : ℕ     -- the accepted source, as an abstract identity
    version : ℕ  -- the version its client gave it

open Snapshot using (version)

-- A change replaces text and version together, and only when it is newer.
change : Snapshot → Snapshot → Snapshot
change (snapshot t v) (snapshot s w) with <-≤-connex w v
... | inj₁ w<v = snapshot t v
... | inj₂ v≤w = snapshot s w

-- A stale change, older or equal, leaves the previous snapshot untouched.
change-stale : ∀ new old → version new ≤ version old → change new old ≡ old
change-stale (snapshot t v) (snapshot s w) v≤w with <-≤-connex w v
... | inj₁ w<v = ⊥-elim (<-irrefl (≤-trans w<v v≤w))
... | inj₂ _ = refl

-- A newer change is accepted whole.
change-newer : ∀ new old → version old < version new → change new old ≡ new
change-newer (snapshot t v) (snapshot s w) w<v with <-≤-connex w v
... | inj₁ _ = refl
... | inj₂ v≤w = ⊥-elim (<-irrefl (≤-trans w<v v≤w))

change-monotone : ∀ new old → version old ≤ version (change new old)
change-monotone (snapshot t v) (snapshot s w) with <-≤-connex w v
... | inj₁ w<v = <⇒≤ w<v
... | inj₂ _ = ≤-refl

-- Changes arrive in any order; the document applies them one by one.
replay : List Snapshot → Snapshot → Snapshot
replay [] d = d
replay (c ∷ cs) d = replay cs (change c d)

-- Whatever arrives, the version never goes back.
replay-monotone : ∀ cs d → version d ≤ version (replay cs d)
replay-monotone [] d = ≤-refl
replay-monotone (c ∷ cs) d =
  ≤-trans (change-monotone c d) (replay-monotone cs (change c d))

------------------------------------------------------------------------
-- A cached result is reused only for the revision it was computed from

record Cell : Set where
  constructor cell
  field
    source : ℕ    -- the current text
    revision : ℕ  -- raised whenever the text really changes
    computed : ℕ  -- the revision the cached result was computed from
    result : ℕ    -- the cached result
    runs : ℕ      -- how often the checker has run

open Cell using (source; revision; computed; result)

-- Opening a document computes nothing.
fresh : ℕ → Cell
fresh src = cell src 1 0 0 0

-- Equal text keeps its revision, so everything cached stays usable.
set : ℕ → Cell → Cell
set new (cell src rev at res n) with src == new
... | true = cell src rev at res n
... | false = cell new (suc rev) at res n

-- A read runs the checker `f` only when the cache is out of date.
get : (ℕ → ℕ) → Cell → Cell
get f (cell src rev at res n) with at == rev
... | true = cell src rev at res n
... | false = cell src rev rev (f src) (suc n)

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero p = refl
==-sound (suc m) (suc n) p rewrite ==-sound m n p = refl

≤⇒≢suc : ∀ {m n} → m ≤ n → ¬ (m ≡ suc n)
≤⇒≢suc p refl = <-irrefl p

-- The cache never claims a future revision, and if it claims the current one
-- its result is the checker's answer for the current text.
record Valid (f : ℕ → ℕ) (c : Cell) : Set where
  constructor valid
  field
    behind : computed c ≤ revision c
    current : computed c ≡ revision c → result c ≡ f (source c)

fresh-valid : ∀ f src → Valid f (fresh src)
fresh-valid f src = valid z≤n (λ ())

-- An edit raises the revision past every cached one: no stale hit follows.
set-valid : ∀ f new c → Valid f c → Valid f (set new c)
set-valid f new (cell src rev at res n) (valid b cur) with src == new
... | true = valid b cur
... | false = valid (m≤n⇒m≤1+n b) (λ at≡ → ⊥-elim (≤⇒≢suc b at≡))

get-valid : ∀ f c → Valid f c → Valid f (get f c)
get-valid f (cell src rev at res n) v with at == rev
... | true = v
... | false = valid ≤-refl (λ _ → refl)

set-source : ∀ new c → source (set new c) ≡ new
set-source new (cell src rev at res n) with src == new in eq
... | true = ==-sound src new eq
... | false = refl

-- Every read returns what a fresh check of the current text returns.
get-fresh : ∀ f c → Valid f c → result (get f c) ≡ f (source c)
get-fresh f (cell src rev at res n) (valid b cur) with at == rev in eq
... | true = cur (==-sound at rev eq)
... | false = refl

-- So after an edit a read answers for the new text, never for the old one.
get-set : ∀ f new c → Valid f c → result (get f (set new c)) ≡ f new
get-set f new c v =
  trans (get-fresh f (set new c) (set-valid f new c v)) (cong f (set-source new c))

-- A second read reuses the first: the checker does not run again.
get-idem : ∀ f c → get f (get f c) ≡ get f c
get-idem f (cell src rev at res n) with at == rev in eq
... | true rewrite eq = refl
... | false rewrite ==-refl rev = refl

-- A change to equal text is no edit: the cell, and its cache, are unchanged.
set-same : ∀ c → set (source c) c ≡ c
set-same (cell src rev at res n) rewrite ==-refl src = refl

-- These laws model one document and one derived result with a pure checker.
-- They do not prove the dependency graph between stages, result backdating,
-- identity limits, closing and reopening, or that the engine's
-- mutable stamps follow this model. It is not a refinement proof of the OxCaml
-- code; the executable cases compare edited results with fresh checks.

------------------------------------------------------------------------
-- Byte and document accounting

-- A workspace keeps `bytes`, the total size of its open documents, and
-- `open_count`. `open_document`, `change`, and `close` update both in place,
-- and `check_size` admits a source only if it fits `max_source_bytes` and,
-- counting the bytes of the other open documents, `max_total_bytes`. The
-- model keeps the open documents as a list of sizes addressed by position
-- and proves that each operation keeps the counters equal to the list's
-- sum and length and within their limits, and that `change` accepts
-- exactly the sources up to `source_byte_limit`, the limit `Sync` replays
-- edits against. OCaml's `bytes > max_total - (bytes - replacing)` is
-- `max_total <ᵇ (bytes ∸ replacing) + bytes` here; they agree while the
-- invariant keeps every quantity between zero and the limit. URIs,
-- identities, versions, the query graph, and ownership checks are not
-- modelled. This is a proof about the model, not a refinement proof of
-- workspace.ml.

open import Agda.Builtin.Nat using (_+_) renaming (_-_ to _∸_; _<_ to _<ᵇ_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

record Limits : Set where
  constructor limits
  field
    max-documents max-source max-total : ℕ

open Limits using (max-documents; max-source; max-total)

record Workspace : Set where
  constructor workspace
  field
    sizes : List ℕ
    open-count bytes : ℕ

open Workspace using (sizes; open-count; bytes)

_∧_ : Bool → Bool → Bool
true ∧ right = right
false ∧ right = false

not : Bool → Bool
not true = false
not false = true

-- `check_size`: true when the source is admitted.
admits : Limits → (others size : ℕ) → Bool
admits limit others size =
  not (max-source limit <ᵇ size) ∧ not (max-total limit <ᵇ others + size)

choose : {A : Set} → Bool → A → A → A
choose true yes no = yes
choose false yes no = no

lookup : List ℕ → ℕ → Maybe ℕ
lookup [] index = nothing
lookup (x ∷ xs) zero = just x
lookup (x ∷ xs) (suc index) = lookup xs index

update : List ℕ → ℕ → ℕ → List ℕ
update [] index size = []
update (x ∷ xs) zero size = size ∷ xs
update (x ∷ xs) (suc index) size = x ∷ update xs index size

remove : List ℕ → ℕ → List ℕ
remove [] index = []
remove (x ∷ xs) zero = xs
remove (x ∷ xs) (suc index) = x ∷ remove xs index

open-document : Limits → Workspace → ℕ → Maybe Workspace
open-document limit (workspace sizes count bytes) size =
  choose (count == max-documents limit) nothing
    (choose (admits limit bytes size)
      (just (workspace (size ∷ sizes) (suc count) (bytes + size)))
      nothing)

change-from : Limits → Workspace → ℕ → ℕ → Maybe ℕ → Maybe Workspace
change-from limit (workspace sizes count bytes) index size (just old) =
  choose (admits limit (bytes ∸ old) size)
    (just (workspace (update sizes index size) count ((bytes ∸ old) + size)))
    nothing
change-from limit ws index size nothing = nothing

change-document : Limits → Workspace → ℕ → ℕ → Maybe Workspace
change-document limit ws index size =
  change-from limit ws index size (lookup (sizes ws) index)

close-from : Workspace → ℕ → Maybe ℕ → Maybe Workspace
close-from (workspace sizes count bytes) index (just old) =
  just (workspace (remove sizes index) (count ∸ 1) (bytes ∸ old))
close-from ws index nothing = nothing

close-document : Workspace → ℕ → Maybe Workspace
close-document ws index = close-from ws index (lookup (sizes ws) index)

sum length : List ℕ → ℕ
sum [] = zero
sum (x ∷ xs) = x + sum xs
length [] = zero
length (x ∷ xs) = suc (length xs)

data All (P : ℕ → Set) : List ℕ → Set where
  [] : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

infixr 4 _,_
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    first : A
    second : B

open _×_ using (first; second)

record Accounted (limit : Limits) (ws : Workspace) : Set where
  constructor accounted
  field
    summed : bytes ws ≡ sum (sizes ws)
    counted : open-count ws ≡ length (sizes ws)
    within-total : bytes ws ≤ max-total limit
    within-documents : open-count ws ≤ max-documents limit
    within-source : All (λ size → size ≤ max-source limit) (sizes ws)

-- The empty workspace is accounted for.
created : ∀ limit → Accounted limit (workspace [] 0 0)
created limit = accounted refl refl z≤n z≤n []

------------------------------------------------------------------------
-- Arithmetic

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-zero : ∀ m → m + zero ≡ m
+-zero zero = refl
+-zero (suc m) = cong suc (+-zero m)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

+-∸ : ∀ m n → (m + n) ∸ m ≡ n
+-∸ zero n = refl
+-∸ (suc m) n = +-∸ m n

≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
≡-≤ refl = ≤-refl

<ᵇ-false : ∀ m n → (m <ᵇ n) ≡ false → n ≤ m
<ᵇ-false m zero refuted = z≤n
<ᵇ-false (suc m) (suc n) refuted = s≤s (<ᵇ-false m n refuted)

<ᵇ-true : ∀ {m n} → n ≤ m → (m <ᵇ n) ≡ false
<ᵇ-true {m} {zero} z≤n = <ᵇ-zero m
  where
  <ᵇ-zero : ∀ m → (m <ᵇ zero) ≡ false
  <ᵇ-zero zero = refl
  <ᵇ-zero (suc m) = refl
<ᵇ-true (s≤s below) = <ᵇ-true below

-- What `check_size` admits.
admitted : ∀ limit others size → admits limit others size ≡ true →
  (size ≤ max-source limit) × (others + size ≤ max-total limit)
admitted limit others size fits
  with max-source limit <ᵇ size in source | max-total limit <ᵇ others + size in total
admitted limit others size refl | false | false =
  <ᵇ-false (max-source limit) size source ,
  <ᵇ-false (max-total limit) (others + size) total

-- And it admits every source within both limits.
admits-within : ∀ limit others size → size ≤ max-source limit →
  others + size ≤ max-total limit → admits limit others size ≡ true
admits-within limit others size source total
  rewrite <ᵇ-true source | <ᵇ-true total = refl

-- The rest of the list after removing the document at a position.
data Split (xs : List ℕ) (index old : ℕ) : Set where
  split : (rest : ℕ) → sum xs ≡ old + rest →
    (∀ size → sum (update xs index size) ≡ size + rest) →
    sum (remove xs index) ≡ rest → Split xs index old

interchange : ∀ a b c → a + (b + c) ≡ b + (a + c)
interchange zero b c = refl
interchange (suc a) b c =
  trans (cong suc (interchange a b c)) (sym (+-suc b (a + c)))

splits : ∀ xs index {old} → lookup xs index ≡ just old → Split xs index old
splits (x ∷ xs) zero refl = split (sum xs) refl (λ size → refl) refl
splits (x ∷ xs) (suc index) found with splits xs index found
... | split rest whole updated removed =
  split (x + rest)
    (trans (cong (x +_) whole) (interchange x _ rest))
    (λ size → trans (cong (x +_) (updated size)) (interchange x size rest))
    (cong (x +_) removed)

length-update : ∀ xs index size → length (update xs index size) ≡ length xs
length-update [] index size = refl
length-update (x ∷ xs) zero size = refl
length-update (x ∷ xs) (suc index) size = cong suc (length-update xs index size)

length-remove : ∀ xs index {old} → lookup xs index ≡ just old →
  suc (length (remove xs index)) ≡ length xs
length-remove (x ∷ xs) zero found = refl
length-remove (x ∷ xs) (suc index) found = cong suc (length-remove xs index found)

all-update : ∀ {P xs} index {size} → All P xs → P size →
  All P (update xs index size)
all-update index [] fits = []
all-update zero (x ∷ xs) fits = fits ∷ xs
all-update (suc index) (x ∷ xs) fits = x ∷ all-update index xs fits

all-remove : ∀ {P xs} index → All P xs → All P (remove xs index)
all-remove index [] = []
all-remove zero (x ∷ xs) = xs
all-remove (suc index) (x ∷ xs) = x ∷ all-remove index xs

+-≤ : ∀ m n {k} → m + n ≤ k → n ≤ k
+-≤ zero n below = below
+-≤ (suc m) n (s≤s below) = m≤n⇒m≤1+n (+-≤ m n below)

≢-< : ∀ {m n} → m ≤ n → (m == n) ≡ false → m < n
≢-< {zero} {zero} z≤n ()
≢-< {zero} {suc n} z≤n different = s≤s z≤n
≢-< (s≤s below) different = s≤s (≢-< below different)

------------------------------------------------------------------------
-- Each operation keeps the accounts

open-accounted : ∀ limit ws size {ws′} → Accounted limit ws →
  open-document limit ws size ≡ just ws′ → Accounted limit ws′
open-accounted limit (workspace sizes count bytes) size
  (accounted summed counted total documents source) opened
  with count == max-documents limit in full
     | admits limit bytes size in fits
open-accounted limit (workspace sizes count bytes) size
  (accounted summed counted total documents source) refl | false | true =
  accounted
    (trans (+-comm bytes size) (cong (size +_) summed))
    (cong suc counted)
    (second (admitted limit bytes size fits))
    (≢-< documents full)
    (first (admitted limit bytes size fits) ∷ source)

change-accounted : ∀ limit ws index size {ws′} → Accounted limit ws →
  change-document limit ws index size ≡ just ws′ → Accounted limit ws′
change-accounted limit (workspace sizes count bytes) index size
  (accounted summed counted total documents source) changed
  with lookup sizes index in found
... | just old with splits sizes index found | admits limit (bytes ∸ old) size in fits
change-accounted limit (workspace sizes count bytes) index size
  (accounted summed counted total documents source) refl
  | just old | split rest whole updated removed | true =
  accounted
    (trans (cong (λ total → (total ∸ old) + size) (trans summed whole))
      (trans (cong (_+ size) (+-∸ old rest))
        (trans (+-comm rest size) (sym (updated size)))))
    (trans counted (sym (length-update sizes index size)))
    (second (admitted limit (bytes ∸ old) size fits))
    documents
    (all-update index source (first (admitted limit (bytes ∸ old) size fits)))

close-accounted : ∀ limit ws index {ws′} → Accounted limit ws →
  close-document ws index ≡ just ws′ → Accounted limit ws′
close-accounted limit (workspace sizes count bytes) index
  (accounted summed counted total documents source) closed
  with lookup sizes index in found
close-accounted limit (workspace sizes count bytes) index
  (accounted summed counted total documents source) refl | just old
  with splits sizes index found
... | split rest whole updated removed =
  accounted
    (trans (cong (_∸ old) (trans summed whole))
      (trans (+-∸ old rest) (sym removed)))
    (trans (cong (_∸ 1) counted)
      (cong (_∸ 1) (sym (length-remove sizes index found))))
    (≤-trans (≡-≤ (trans (cong (_∸ old) (trans summed whole)) (+-∸ old rest)))
      (+-≤ old rest (≤-trans (≡-≤ (sym (trans summed whole))) total)))
    (≤-trans (≡-≤ (trans (cong (_∸ 1) counted)
      (cong (_∸ 1) (sym (length-remove sizes index found)))))
      (≤-trans (m≤n⇒m≤1+n ≤-refl)
        (≤-trans (≡-≤ (length-remove sizes index found))
          (≤-trans (≡-≤ (sym counted)) documents))))
    (all-remove index source)

-- `change` admits exactly the sources up to `source_byte_limit`, which is
-- min max_source (max_total - (bytes - old)).
change-within : ∀ limit ws index old size → lookup (sizes ws) index ≡ just old →
  size ≤ max-source limit → (bytes ws ∸ old) + size ≤ max-total limit →
  change-document limit ws index size ≡
  just (workspace (update (sizes ws) index size) (open-count ws)
    ((bytes ws ∸ old) + size))
change-within limit (workspace sizes count bytes) index old size found source total
  rewrite found | admits-within limit (bytes ∸ old) size source total = refl
