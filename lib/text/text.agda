{-# OPTIONS --safe --without-K #-}

module text where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A text is a sequence of scalars stored as well-formed UTF-8. The model
-- keeps of a scalar only what the laws depend on: how many continuation
-- bytes follow its leading byte (zero to three in UTF-8, any number here).

private
  variable
    A B : Set

Scalar : Set
Scalar = ℕ

Text : Set
Text = List Scalar

infixr 5 _++_

_++_ : List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : List A → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)

drop : ℕ → List A → List A
drop zero xs = xs
drop (suc n) [] = []
drop (suc n) (x ∷ xs) = drop n xs

------------------------------------------------------------------------
-- Appending: texts form a monoid, so chunked construction is well defined

++-identityʳ : ∀ (xs : List A) → xs ++ [] ≡ xs
++-identityʳ [] = refl
++-identityʳ (x ∷ xs) rewrite ++-identityʳ xs = refl

++-assoc : ∀ (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs rewrite ++-assoc xs ys zs = refl

length-++ : ∀ (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ [] ys = refl
length-++ (x ∷ xs) ys rewrite length-++ xs ys = refl

------------------------------------------------------------------------
-- Traversal: folds visit scalars in order, without intermediate lists

foldl : (B → A → B) → B → List A → B
foldl f z [] = z
foldl f z (x ∷ xs) = foldl f (f z x) xs

-- Folding an append continues from where the first fold stopped.
foldl-++ : ∀ (f : B → A → B) z xs ys →
  foldl f z (xs ++ ys) ≡ foldl f (foldl f z xs) ys
foldl-++ f z [] ys = refl
foldl-++ f z (x ∷ xs) ys = foldl-++ f (f z x) xs ys

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl

-- Counting with a fold is the scalar count, from any starting count.
foldl-count : ∀ n (xs : List A) → foldl (λ c _ → suc c) n xs ≡ length xs + n
foldl-count n [] = refl
foldl-count n (x ∷ xs) rewrite foldl-count (suc n) xs = +-suc (length xs) n

------------------------------------------------------------------------
-- Storage: each scalar is a leading byte and its continuation bytes

data Byte : Set where
  lead cont : Byte

replicate : ℕ → A → List A
replicate zero x = []
replicate (suc n) x = x ∷ replicate n x

bytes : Text → List Byte
bytes [] = []
bytes (s ∷ ss) = lead ∷ replicate s cont ++ bytes ss

-- Appending the bytes of two texts stores their appended scalars, so a
-- buffer fed only valid text and scalars always holds valid text.
bytes-++ : ∀ xs ys → bytes (xs ++ ys) ≡ bytes xs ++ bytes ys
bytes-++ [] ys = refl
bytes-++ (s ∷ xs) ys
  rewrite bytes-++ xs ys | ++-assoc (replicate s cont) (bytes xs) (bytes ys) = refl

------------------------------------------------------------------------
-- Boundaries: the one-byte test accepts exactly the scalar-aligned cuts

-- `boundary` sees the bytes from an offset on: the end of the text and any
-- byte that is not a continuation byte start a scalar.
boundary : List Byte → Bool
boundary [] = true
boundary (lead ∷ _) = true
boundary (cont ∷ _) = false

infix 4 _≤_ _<_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

drop-length-++ : ∀ (xs ys : List A) → drop (length xs) (xs ++ ys) ≡ ys
drop-length-++ [] ys = refl
drop-length-++ (x ∷ xs) ys = drop-length-++ xs ys

drop-+-++ : ∀ (xs : List A) n ys → drop (length xs + n) (xs ++ ys) ≡ drop n ys
drop-+-++ [] n ys = refl
drop-+-++ (x ∷ xs) n ys = drop-+-++ xs n ys

boundary-bytes : ∀ ys → boundary (bytes ys) ≡ true
boundary-bytes [] = refl
boundary-bytes (s ∷ ss) = refl

-- Every cut between two scalars passes the test, so every scalar-aligned
-- range can be borrowed.
aligned-boundary : ∀ xs ys →
  boundary (drop (length (bytes xs)) (bytes (xs ++ ys))) ≡ true
aligned-boundary xs ys
  rewrite bytes-++ xs ys | drop-length-++ (bytes xs) (bytes ys) = boundary-bytes ys

cont-run : ∀ {k n} rest → k < n →
  boundary (drop k (replicate n cont ++ rest)) ≡ false
cont-run {zero} rest (s≤s p) = refl
cont-run {suc k} rest (s≤s p) = cont-run rest p

-- Every cut inside a scalar fails the test, so a borrowed range never
-- splits a scalar and a cursor never decodes from the middle of one.
split-boundary : ∀ xs s ys k → k < s →
  boundary (drop (length (bytes xs) + suc k) (bytes (xs ++ s ∷ ys))) ≡ false
split-boundary xs s ys k k<s
  rewrite bytes-++ xs (s ∷ ys)
        | drop-+-++ (bytes xs) (suc k) (bytes (s ∷ ys)) = cont-run (bytes ys) k<s

------------------------------------------------------------------------
-- Views: a borrowed range remembers where it lies in its parent

record View (parent : Text) : Set where
  constructor view
  field
    before selected after : Text
    origin : parent ≡ before ++ selected ++ after

open View using (before; selected)

-- Detaching copies the selected scalars and forgets the parent.
detach : ∀ {parent} → View parent → Text
detach = selected

nest : ∀ (b b′ s a′ a : List A) →
  b ++ (b′ ++ s ++ a′) ++ a ≡ (b ++ b′) ++ s ++ a′ ++ a
nest b b′ s a′ a
  rewrite ++-assoc b′ (s ++ a′) a
        | ++-assoc s a′ a
        | ++-assoc b b′ (s ++ a′ ++ a) = refl

-- A view of a view is a view of the original parent: relative offsets
-- compose, and the result still selects whole scalars of the parent.
subslice : ∀ {parent} (outer : View parent) → View (detach outer) → View parent
subslice (view b .(b′ ++ s ++ a′) a refl) (view b′ s a′ refl) =
  view (b ++ b′) s (a′ ++ a) (nest b b′ s a′ a)

subslice-detach : ∀ {parent} (outer : View parent) (inner : View (detach outer)) →
  detach (subslice outer inner) ≡ detach inner
subslice-detach (view b .(b′ ++ s ++ a′) a refl) (view b′ s a′ refl) = refl

-- Its absolute byte offset is the outer offset plus the relative one.
subslice-offset : ∀ {parent} (outer : View parent) (inner : View (detach outer)) →
  length (bytes (before (subslice outer inner)))
    ≡ length (bytes (before outer)) + length (bytes (before inner))
subslice-offset (view b .(b′ ++ s ++ a′) a refl) (view b′ s a′ refl)
  rewrite bytes-++ b b′ = length-++ (bytes b) (bytes b′)

------------------------------------------------------------------------
-- Every offset is one of the two kinds of cut

data ⊥ : Set where

infixr 1 _⊎_

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

infixr 2 _×_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

sym : ∀ {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

length-replicate : ∀ n (x : A) → length (replicate n x) ≡ n
length-replicate zero x = refl
length-replicate (suc n) x = cong suc (length-replicate n x)

-- The bytes of a scalar and the text after it.
length-bytes : ∀ s ss → length (bytes (s ∷ ss)) ≡ suc (s + length (bytes ss))
length-bytes s ss =
  cong suc (trans (length-++ (replicate s cont) (bytes ss))
    (cong (λ n → n + length (bytes ss)) (length-replicate s cont)))

-- An offset inside the bytes of a text either falls between two scalars or
-- inside the continuation bytes of one.
data Cut (xs : Text) (o : ℕ) : Set where
  aligned : ∀ pre post → xs ≡ pre ++ post → o ≡ length (bytes pre) → Cut xs o
  inside : ∀ pre s post k → k < s → xs ≡ pre ++ s ∷ post →
    o ≡ length (bytes pre) + suc k → Cut xs o

-- An offset after one scalar's leading byte lies in its continuation bytes
-- or past them.
split-offset : ∀ s o n → o ≤ s + n →
  (o < s) ⊎ Σ ℕ (λ o′ → (o ≡ s + o′) × (o′ ≤ n))
split-offset zero o n le = inj₂ (o , (refl , le))
split-offset (suc s) zero n le = inj₁ (s≤s z≤n)
split-offset (suc s) (suc o) n (s≤s le) with split-offset s o n le
... | inj₁ below = inj₁ (s≤s below)
... | inj₂ (o′ , (eq , le′)) = inj₂ (o′ , (cong suc eq , le′))

-- A cut of the rest of the text is a cut of the whole, one scalar later.
later : ∀ s ss {o′} → Cut ss o′ → Cut (s ∷ ss) (suc (s + o′))
later s ss (aligned pre post eq at) =
  aligned (s ∷ pre) post (cong (s ∷_) eq)
    (trans (cong (λ n → suc (s + n)) at) (sym (length-bytes s pre)))
later s ss (inside pre t post k k<t eq at) =
  inside (s ∷ pre) t post k k<t (cong (s ∷_) eq)
    (trans (cong (λ n → suc (s + n)) at)
      (trans (cong suc (sym (+-assoc s (length (bytes pre)) (suc k))))
        (cong (λ n → n + suc k) (sym (length-bytes s pre)))))
  where
  +-assoc : ∀ l m n → (l + m) + n ≡ l + (m + n)
  +-assoc zero m n = refl
  +-assoc (suc l) m n = cong suc (+-assoc l m n)

cut : ∀ xs o → o ≤ length (bytes xs) → Cut xs o
cut [] zero le = aligned [] [] refl refl
cut (s ∷ ss) zero le = aligned [] (s ∷ ss) refl refl
cut (s ∷ ss) (suc o) le with
  split-offset s o (length (bytes ss))
    (shrink (subst-≤ (length-bytes s ss) le))
  where
  subst-≤ : ∀ {m n} → m ≡ n → suc o ≤ m → suc o ≤ n
  subst-≤ refl le = le
  shrink : suc o ≤ suc (s + length (bytes ss)) → o ≤ s + length (bytes ss)
  shrink (s≤s le) = le
... | inj₁ below = inside [] s ss o below refl refl
... | inj₂ (o′ , (refl , le′)) = later s ss (cut ss o′ le′)

-- `boundary` is exact: the offsets it accepts are precisely those between
-- two scalars, so `slice` borrows exactly the scalar-aligned ranges and
-- `next` decodes only from the start of a scalar.
true≢false : true ≡ false → ⊥
true≢false ()

Aligned : Text → ℕ → Set
Aligned xs o = Σ Text (λ pre → Σ Text (λ post →
  (xs ≡ pre ++ post) × (o ≡ length (bytes pre))))

from-cut : ∀ {xs o} → Cut xs o → boundary (drop o (bytes xs)) ≡ true →
  Aligned xs o
from-cut (aligned pre post refl refl) b = pre , (post , (refl , refl))
from-cut (inside pre s post k k<s refl refl) b with
  true≢false (trans (sym b) (split-boundary pre s post k k<s))
... | ()

boundary-exact : ∀ xs o → o ≤ length (bytes xs) →
  boundary (drop o (bytes xs)) ≡ true → Aligned xs o
boundary-exact xs o le = from-cut (cut xs o le)

------------------------------------------------------------------------
-- Cursors: `next` decodes one scalar, and `fold_slice` repeats it

-- Utf8.decode at the start of a scalar: the leading byte and the run of
-- continuation bytes after it give the scalar and its width.
count : List Byte → ℕ
count (cont ∷ bs) = suc (count bs)
count bs = zero

skip : List Byte → List Byte
skip (cont ∷ bs) = skip bs
skip bs = bs

decode : List Byte → Σ ℕ (λ _ → List Byte) ⊎ List Byte
decode (lead ∷ bs) = inj₁ (count bs , skip bs)
decode bs = inj₂ bs

count-run : ∀ s ss → count (replicate s cont ++ bytes ss) ≡ s
count-run zero [] = refl
count-run zero (t ∷ ts) = refl
count-run (suc s) ss = cong suc (count-run s ss)

skip-run : ∀ s ss → skip (replicate s cont ++ bytes ss) ≡ bytes ss
skip-run zero [] = refl
skip-run zero (t ∷ ts) = refl
skip-run (suc s) ss = skip-run s ss

-- `next` at the start of a scalar returns it and the offset after it.
decode-bytes : ∀ s ss → decode (bytes (s ∷ ss)) ≡ inj₁ (s , bytes ss)
decode-bytes s ss =
  cong₂ (λ n r → inj₁ (n , r)) (count-run s ss) (skip-run s ss)
  where
  cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} →
    x ≡ y → u ≡ v → f x u ≡ f y v
  cong₂ f refl refl = refl

-- The loop of fold_slice: while bytes remain, decode a scalar, apply the
-- action, and continue after it. [fuel] bounds the iterations; `next`
-- raising is [nothing].
mutual
  walk : ℕ → (B → Scalar → B) → B → List Byte → Σ B (λ _ → Bool)
  walk fuel f z [] = z , true
  walk zero f z (b ∷ bs) = z , false
  walk (suc fuel) f z (b ∷ bs) = continue fuel f z (decode (b ∷ bs))

  continue : ℕ → (B → Scalar → B) → B → Σ ℕ (λ _ → List Byte) ⊎ List Byte →
    Σ B (λ _ → Bool)
  continue fuel f z (inj₁ (s , rest)) = walk fuel f (f z s) rest
  continue fuel f z (inj₂ rest) = z , false

-- With one iteration per scalar, the loop folds the scalars in order and
-- finishes.
walk-bytes : ∀ fuel (f : B → Scalar → B) z xs → length xs ≤ fuel →
  walk fuel f z (bytes xs) ≡ (foldl f z xs , true)
walk-bytes fuel f z [] le = refl
walk-bytes (suc fuel) f z (s ∷ ss) (s≤s le) =
  trans (cong (continue fuel f z) (decode-bytes s ss))
    (walk-bytes fuel f (f z s) ss le)

-- Every scalar has at least one byte, so the byte length is enough fuel:
-- the loop, which runs while the offset is below the byte length, ends.
scalars-≤-bytes : ∀ xs → length xs ≤ length (bytes xs)
scalars-≤-bytes [] = z≤n
scalars-≤-bytes (s ∷ ss) =
  subst-≤ (length-bytes s ss) (s≤s (≤-+ʳ s (scalars-≤-bytes ss)))
  where
  subst-≤ : ∀ {m n k} → n ≡ k → m ≤ k → m ≤ n
  subst-≤ refl le = le
  ≤-+ʳ : ∀ s {m n} → m ≤ n → m ≤ s + n
  ≤-+ʳ zero le = le
  ≤-+ʳ (suc s) le = ≤-step (≤-+ʳ s le)
    where
    ≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
    ≤-step z≤n = z≤n
    ≤-step (s≤s le) = s≤s (≤-step le)

fold-slice : ∀ (f : B → Scalar → B) z xs →
  walk (length (bytes xs)) f z (bytes xs) ≡ (foldl f z xs , true)
fold-slice f z xs = walk-bytes (length (bytes xs)) f z xs (scalars-≤-bytes xs)

-- scalar_length runs the same loop with a counter.
scalar-length : ∀ xs →
  walk (length (bytes xs)) (λ c _ → suc c) zero (bytes xs) ≡ ((length xs + zero) , true)
scalar-length xs =
  trans (fold-slice (λ c _ → suc c) zero xs)
    (cong (λ n → n , true) (foldl-count zero xs))

-- These are laws of a sequence model. They do not prove that the OxCaml code
-- refines it: the UTF-8 validation that admits a string as text, scalar
-- values, byte offsets as machine integers, borrowing without copying, parent
-- retention and its release by `detach`, and allocation are covered by the
-- executable tests. The model's bytes carry only the lead/continuation
-- distinction that boundaries and widths depend on.
