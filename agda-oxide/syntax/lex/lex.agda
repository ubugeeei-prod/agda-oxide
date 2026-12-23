{-# OPTIONS --safe --without-K #-}

module lex where

open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)

open import Agda.Builtin.Equality using (_≡_; refl)

open import Agda.Builtin.Nat using () renaming (_<_ to _<ᵇ_; _-_ to _∸_)

open import tokens public using
  (sym; trans; cong; suc-injective; +-suc; _≤_; z≤n; s≤s; m≤n⇒m≤1+n;
   minimum; fits-minimum; _++_; length; sum; concat; take; drop; take-++-drop;
   InstanceDelimiter; opening; closing; instance-delimiter; opening-bytes;
   closing-bytes; opening-inside-word; closing-inside-word; Positive; []⁺; suc∷;
   module Scan; spellings; drop-length; concat-spellings; lossless; drop-sum;
   remaining-spellings; final-code-lossless; bytewise; bytewise-ones;
   bytewise-lossless; significant; indices; significant-size; plain-run;
   AllPlain; empty-plain; cons-plain; skip-plain-prefix; Span; span;
   Tiles; done; next; span-starts; first-or; read-spans; first-start;
   recover-width; read-span-starts; _++ˢ_; tiles-++; widths; +-assoc;
   tiles-sum; slices; slices-cut; tiles-lossless; ==-true; below-unequal;
   ≤-trans; ≤-refl; ≤-+ʳ; module Loop; scan-lossless; _×′_; _,′_;
   byte-at)
open import runs public using (module Classes)
open import agda_scan public using (module Branches)
open import literate public using (Op; consume; code; module Layers; layers-lossless)
open import markup_scan public using
  (module Moded-loop; Mode; agda; content; tag; module Markup; markup-lossless)

-- `scan` with the branches of `scan_one` is lossless for every source and
-- every decoder with the contract of `utf8.agda`.
scanner-lossless : ∀ bs (decode-width : ℕ → ℕ) (valid unicode-space literal-space lambda-before : ℕ → Bool)
  (width-progress : ∀ p → suc p ≤ length bs → 1 ≤ decode-width p)
  (width-within : ∀ p → suc p ≤ length bs → p + decode-width p ≤ length bs) →
  let open Branches (length bs) (byte-at bs) decode-width valid unicode-space literal-space
                    lambda-before width-progress width-within
        using (token-width; token-width-positive; token-width-within) in
  concat (slices (Loop.scan (length bs) token-width token-width-positive token-width-within) bs) ≡ bs
scanner-lossless bs decode-width valid unicode-space literal-space lambda-before wp ww =
  tiles-lossless bs
    (Branches.scanner-tiles (length bs) (byte-at bs) decode-width valid unicode-space literal-space
      lambda-before wp ww)

------------------------------------------------------------------------
-- Lines and columns

-- `advance` moves the line and column by one scalar. A line feed or a
-- carriage return starts the next line at column 1; CRLF moves two bytes
-- and counts once. A tab moves to `column + (8 - ((column - 1) land 7))`.
-- Every other scalar, a malformed byte included, moves one column. The bulk
-- paths of `skip_plain`, `scan_word` and `scan_space` add the bytes they
-- skip to the column. Those bytes are plain ASCII: one scalar and one
-- column each.
data Scalar : Set where
  line-end tab other : Scalar

record Place : Set where
  constructor place
  field
    line column : ℕ

-- `n land 7` for a natural number, and the quotient it leaves.
rem8 : ℕ → ℕ
rem8 (suc (suc (suc (suc (suc (suc (suc (suc n)))))))) = rem8 n
rem8 n = n

div8 : ℕ → ℕ
div8 (suc (suc (suc (suc (suc (suc (suc (suc n)))))))) = suc (div8 n)
div8 n = zero

eight-times : ℕ → ℕ
eight-times zero = zero
eight-times (suc q) = 8 + eight-times q

rem8-split : ∀ n → n ≡ rem8 n + eight-times (div8 n)
rem8-split zero = refl
rem8-split (suc zero) = refl
rem8-split (suc (suc zero)) = refl
rem8-split (suc (suc (suc zero))) = refl
rem8-split (suc (suc (suc (suc zero)))) = refl
rem8-split (suc (suc (suc (suc (suc zero))))) = refl
rem8-split (suc (suc (suc (suc (suc (suc zero)))))) = refl
rem8-split (suc (suc (suc (suc (suc (suc (suc zero))))))) = refl
rem8-split (suc (suc (suc (suc (suc (suc (suc (suc n)))))))) =
  trans (cong (λ m → 8 + m) (rem8-split n)) (interchange 8 (rem8 n) (eight-times (div8 n)))
  where
  interchange : ∀ a b c → a + (b + c) ≡ b + (a + c)
  interchange a b c =
    trans (sym (+-assoc a b c)) (trans (cong (λ x → x + c) (+-comm a b)) (+-assoc b a c))
    where
    +-comm : ∀ x y → x + y ≡ y + x
    +-comm zero y = sym (+-zero y)
      where
      +-zero : ∀ m → m + zero ≡ m
      +-zero zero = refl
      +-zero (suc m) = cong suc (+-zero m)
    +-comm (suc x) y = trans (cong suc (+-comm x y)) (sym (+-suc y x))

rem8-below : ∀ n → suc (rem8 n) ≤ 8
rem8-below zero = s≤s z≤n
rem8-below (suc zero) = s≤s (s≤s z≤n)
rem8-below (suc (suc zero)) = s≤s (s≤s (s≤s z≤n))
rem8-below (suc (suc (suc zero))) = s≤s (s≤s (s≤s (s≤s z≤n)))
rem8-below (suc (suc (suc (suc zero)))) = s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))
rem8-below (suc (suc (suc (suc (suc zero))))) = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
rem8-below (suc (suc (suc (suc (suc (suc zero)))))) = s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
rem8-below (suc (suc (suc (suc (suc (suc (suc zero))))))) = ≤-refl 8
rem8-below (suc (suc (suc (suc (suc (suc (suc (suc n)))))))) = rem8-below n

tab-stop : ℕ → ℕ
tab-stop c = c + (8 ∸ rem8 (c ∸ 1))

-- A tab from column 1 + m moves to column 1 + 8 (q + 1), where q is m's
-- quotient by 8: the next tab stop strictly after it, at most eight
-- columns on.
∸-gap′ : ∀ {a c} → a ≤ c → a + (c ∸ a) ≡ c
∸-gap′ {zero} {c} z≤n = refl
∸-gap′ {suc a} {suc c} (s≤s x) = cong suc (∸-gap′ x)

tab-stop-next : ∀ m → tab-stop (suc m) ≡ suc (eight-times (suc (div8 m)))
tab-stop-next m =
  cong suc (trans (cong (λ x → x + (8 ∸ rem8 m)) (rem8-split m))
    (trans (+-assoc (rem8 m) (eight-times (div8 m)) (8 ∸ rem8 m))
      (trans (cong (rem8 m +_) (+-comm′ (eight-times (div8 m)) (8 ∸ rem8 m)))
        (trans (sym (+-assoc (rem8 m) (8 ∸ rem8 m) (eight-times (div8 m))))
          (cong (_+ eight-times (div8 m)) (∸-gap′ (≤-step″ (rem8-below m))))))))
  where
  ≤-step″ : ∀ {a c} → suc a ≤ c → a ≤ c
  ≤-step″ {zero} le = z≤n
  ≤-step″ {suc a} (s≤s le) = s≤s (≤-step″ le)
  +-comm′ : ∀ x y → x + y ≡ y + x
  +-comm′ zero y = sym (+-zero′ y)
    where
    +-zero′ : ∀ k → k + zero ≡ k
    +-zero′ zero = refl
    +-zero′ (suc k) = cong suc (+-zero′ k)
  +-comm′ (suc x) y = trans (cong suc (+-comm′ x y)) (sym (+-suc y x))

-- So the column after a tab is one past a multiple of eight …
tab-stop-aligned : ∀ m → rem8 (tab-stop (suc m) ∸ 1) ≡ 0
tab-stop-aligned m = trans (cong (λ c → rem8 (c ∸ 1)) (tab-stop-next m)) (aligned (suc (div8 m)))
  where
  aligned : ∀ q → rem8 (eight-times q) ≡ 0
  aligned zero = refl
  aligned (suc q) = aligned q

-- … strictly after the column, and at most eight columns on.
tab-stop-moves : ∀ c → suc c ≤ tab-stop c
tab-stop-moves c = ≤-trans (≡-≤″ (sym (+-one c))) (+-monoʳ″ c (gap-one (rem8 (c ∸ 1)) (rem8-below (c ∸ 1))))
  where
  ≡-≤″ : ∀ {a b} → a ≡ b → a ≤ b
  ≡-≤″ {a} refl = ≤-refl a
  +-one : ∀ k → k + 1 ≡ suc k
  +-one zero = refl
  +-one (suc k) = cong suc (+-one k)
  +-monoʳ″ : ∀ k {a b} → a ≤ b → k + a ≤ k + b
  +-monoʳ″ zero x = x
  +-monoʳ″ (suc k) x = s≤s (+-monoʳ″ k x)
  gap-one : ∀ r → suc r ≤ 8 → 1 ≤ 8 ∸ r
  gap-one r le = positive-gap le
    where
    positive-gap : ∀ {a b} → suc a ≤ b → 1 ≤ b ∸ a
    positive-gap {zero} {suc b} (s≤s x) = s≤s z≤n
    positive-gap {suc a} {suc b} (s≤s x) = positive-gap x

-- One scalar, as `advance` moves the place.
step-place : Place → Scalar → Place
step-place (place l c) line-end = place (suc l) 1
step-place (place l c) tab = place l (tab-stop c)
step-place (place l c) other = place l (suc c)

infixr 5 _++ᶜ_

_++ᶜ_ : List Scalar → List Scalar → List Scalar
[] ++ᶜ ys = ys
(x ∷ xs) ++ᶜ ys = x ∷ (xs ++ᶜ ys)

walk : Place → List Scalar → Place
walk p [] = p
walk p (s ∷ ss) = walk (step-place p s) ss

-- Walking a prefix and then the rest is walking both: the place a token
-- records is the walk over every scalar before it.
walk-++ : ∀ p xs ys → walk p (xs ++ᶜ ys) ≡ walk (walk p xs) ys
walk-++ p [] ys = refl
walk-++ p (x ∷ xs) ys = walk-++ (step-place p x) xs ys

-- A run of plain scalars moves the column by its length and keeps the
-- line, as the bulk paths add `position - start`.
plains : ℕ → List Scalar
plains zero = []
plains (suc k) = other ∷ plains k

walk-plains : ∀ l c k → walk (place l c) (plains k) ≡ place l (c + k)
walk-plains l c zero = cong (place l) (sym (+-zero c))
  where
  +-zero : ∀ m → m + zero ≡ m
  +-zero zero = refl
  +-zero (suc m) = cong suc (+-zero m)
walk-plains l c (suc k) = trans (walk-plains l (suc c) k) (cong (place l) (sym (+-suc c k)))

-- The line is one more than the line ends walked over.
ends : List Scalar → ℕ
ends [] = zero
ends (line-end ∷ ss) = suc (ends ss)
ends (tab ∷ ss) = ends ss
ends (other ∷ ss) = ends ss

walk-line : ∀ p ss → Place.line (walk p ss) ≡ Place.line p + ends ss
walk-line (place l c) [] = sym (+-zero l)
  where
  +-zero : ∀ m → m + zero ≡ m
  +-zero zero = refl
  +-zero (suc m) = cong suc (+-zero m)
walk-line (place l c) (line-end ∷ ss) = trans (walk-line (place (suc l) 1) ss) (sym (+-suc l (ends ss)))
walk-line (place l c) (tab ∷ ss) = walk-line (place l (tab-stop c)) ss
walk-line (place l c) (other ∷ ss) = walk-line (place l (suc c)) ss

-- The scalars of a byte string as `advance` takes them: CR LF is one line
-- end, a lone CR or LF is one, a tab is a tab, and every other byte stands
-- for itself; multi-byte scalars count once by `scan_word` and `advance`.
-- For ASCII text this is exact; the tests cover multi-byte scalars.
ascii-scalars : List ℕ → List Scalar
ascii-scalars [] = []
ascii-scalars (13 ∷ 10 ∷ bs) = line-end ∷ ascii-scalars bs
ascii-scalars (b ∷ bs) =
  choose′ (b == 10) line-end (choose′ (b == 13) line-end (choose′ (b == 9) tab other))
    ∷ ascii-scalars bs
  where
  choose′ : Bool → Scalar → Scalar → Scalar
  choose′ true x y = x
  choose′ false x y = y

-- CRLF counts as one line end, so Windows and Unix text agree on lines.
crlf-once : ∀ bs → ends (ascii-scalars (13 ∷ 10 ∷ bs)) ≡ suc (ends (ascii-scalars bs))
crlf-once bs = refl
