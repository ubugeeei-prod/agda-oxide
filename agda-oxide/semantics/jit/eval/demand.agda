{-# OPTIONS --safe --without-K #-}

module demand where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import proof_prelude using (+-assoc; +-suc; +-comm; cong₂; sym; trans)
open import admission using (_≤_; z≤n; s≤s; total; plus; beats)

-- One column per site. For a full future window only demand that
-- appeared in both equally long halves can contribute to the forecast.
common : Nat → Nat → Nat
common zero y = zero
common (suc x) zero = zero
common (suc x) (suc y) = suc (common x y)

older : ∀ x y → common x y ≤ x
older zero y = z≤n
older (suc x) zero = z≤n
older (suc x) (suc y) = s≤s (older x y)

newer : ∀ x y → common x y ≤ y
newer zero y = z≤n
newer (suc x) zero = z≤n
newer (suc x) (suc y) = s≤s (newer x y)

greatest : ∀ {n x y} → n ≤ x → n ≤ y → n ≤ common x y
greatest z≤n q = z≤n
greatest (s≤s p) (s≤s q) = s≤s (greatest p q)

weaken : ∀ {x y} → x ≤ y → x ≤ suc y
weaken z≤n = z≤n
weaken (s≤s p) = s≤s (weaken p)

add : ∀ {x y a b} → x ≤ y → a ≤ b → x + a ≤ y + b
add {y = zero} z≤n q = q
add {y = suc y} z≤n q = weaken (add {y = y} z≤n q)
add (s≤s p) q = s≤s (add p q)

forecast : List Nat → List Nat → List Nat
forecast [] ys = []
forecast (x ∷ xs) [] = []
forecast (x ∷ xs) (y ∷ ys) = common x y ∷ forecast xs ys

-- A full forecast cannot claim more entries than either observation.
prefix-bound : ∀ xs ys → total (forecast xs ys) ≤ total xs
prefix-bound [] ys = z≤n
prefix-bound (x ∷ xs) [] = z≤n
prefix-bound (x ∷ xs) (y ∷ ys) = add (older x y) (prefix-bound xs ys)

recent-bound : ∀ xs ys → total (forecast xs ys) ≤ total ys
recent-bound [] ys = z≤n
recent-bound (x ∷ xs) [] = z≤n
recent-bound (x ∷ xs) (y ∷ ys) = add (newer x y) (recent-bound xs ys)

-- Reuse the entire observed prefix after deferral. Each hit fits in
-- the doubled width, even if every entry went to the same site.
advance : ∀ {x y width} → x ≤ width → y ≤ width → x + y ≤ width + width
advance p q = add p q

-- Each input position is published, retained at its original width,
-- or dropped. The result lists the remaining positions in order and
-- charges exactly the published widths.
data Batch : List Nat → List Nat → Nat → Set where
  done : Batch [] [] zero
  drop : ∀ {w xs ys a} → Batch xs ys a → Batch (w ∷ xs) ys a
  keep : ∀ {w xs ys a} → Batch xs ys a → Batch (w ∷ xs) (w ∷ ys) a
  publish : ∀ {w xs ys a} → Batch xs ys a → Batch (w ∷ xs) ys (w + a)

exchange : ∀ x y z → x + (y + z) ≡ y + (x + z)
exchange x zero z = refl
exchange x (suc y) z rewrite +-suc x (y + z) | exchange x y z = refl

-- Two selections from successively compacted slots can be realized by
-- a single pass through the original positions, each used at most once.
compose : ∀ {xs ys zs a b} → Batch xs ys a → Batch ys zs b → Batch xs zs (a + b)
compose done done = done
compose (drop p) q = drop (compose p q)
compose {b = b} (publish {w} {a = a} p) q rewrite +-assoc w a b =
  publish (compose p q)
compose (keep p) (drop q) = drop (compose p q)
compose (keep p) (keep q) = keep (compose p q)
compose (keep {w} {a = a} p) (publish {a = b} q) rewrite exchange a w b =
  publish (compose p q)

budget : ∀ {a b room limit} → a + room ≡ limit → b ≤ room → a + b ≤ limit
budget {a} refl fit = plus a fit

-- A provisional batch has already covered its fixed fee. Subtract
-- it once. Comparing the remaining margin to each selected gain
-- gives the same strict test as removing that winner individually.
cancel : ∀ n x y → beats (n + x) (n + y) ≡ beats x y
cancel zero x y = refl
cancel (suc n) x y = cancel n x y

pivotal : ∀ gain others fee margin →
          gain + others ≡ fee + margin →
          beats margin gain ≡ beats others fee
pivotal gain others fee margin eq =
  trans (sym (cancel fee margin gain))
    (trans (cong₂ beats (sym eq) (+-comm fee gain))
           (cancel gain others fee))

-- After repricing, a winner may be discarded. A subsequence of a
-- previously selected set fits whenever that set fit.
data Retain : List Nat → List Nat → Set where
  empty : Retain [] []
  discard : ∀ {w xs ys} → Retain xs ys → Retain (w ∷ xs) ys
  accept : ∀ {w xs ys} → Retain xs ys → Retain (w ∷ xs) (w ∷ ys)

slack : ∀ {x y} w → x ≤ y → x ≤ w + y
slack zero p = p
slack (suc w) p = weaken (slack w p)

width : ∀ {xs ys} → Retain xs ys → total ys ≤ total xs
width empty = z≤n
width (discard {w} p) = slack w (width p)
width (accept {w} p) = plus w (width p)
