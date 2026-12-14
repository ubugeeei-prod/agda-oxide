{-# OPTIONS --safe --without-K #-}

module demand where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import admission using (_≤_; z≤n; s≤s; total; plus)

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
