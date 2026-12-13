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

-- These are laws of a sequence model. They do not prove that the OxCaml code
-- refines it: the UTF-8 validation that admits a string as text, scalar
-- values, byte offsets as machine integers, borrowing without copying, parent
-- retention and its release by `detach`, and allocation are covered by the
-- executable tests. Nor is it proved here that every in-range offset is one
-- of the two kinds of cut above, which the boundary laws leave implicit.
