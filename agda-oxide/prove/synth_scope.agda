{-# OPTIONS --safe --without-K #-}
module synth_scope where

-- A model of `fresh` in synth_scope.ml with names as numbers. A binder
-- keeps its own name when that is free; otherwise the first free base
-- name is taken, and failing that a numbered name past every name in use.
--
-- The proof shows that the chosen name is never in use, so a lambda the
-- search introduces never captures a name in scope or in the context. It
-- does not cover `renderable`, the keyword list, or the scope index.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_; _<_)

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data _∈_ (x : Nat) : List Nat → Set where
  here  : ∀ {xs} → x ∈ (x ∷ xs)
  there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

member : Nat → List Nat → Bool
member x [] = false
member x (y ∷ ys) with x == y
... | true = true
... | false = member x ys

==-refl : ∀ x → (x == x) ≡ true
==-refl zero = refl
==-refl (suc x) = ==-refl x

true≢false : true ≡ false → ⊥
true≢false ()

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl equal = equal

absent : ∀ x ys → member x ys ≡ false → ¬ (x ∈ ys)
absent x [] result ()
absent x (y ∷ ys) result inside with x == y in equal
absent x (y ∷ ys) () inside | true
absent x (x ∷ ys) result here | false =
  true≢false (trans (sym (==-refl x)) equal)
absent x (y ∷ ys) result (there inside) | false = absent x ys result inside

------------------------------------------------------------------------
-- Past every name in use

max : Nat → Nat → Nat
max zero n = n
max (suc m) zero = suc m
max (suc m) (suc n) = suc (max m n)

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n below = z≤n
≤-trans (s≤s left) (s≤s right) = s≤s (≤-trans left right)

left-≤-max : ∀ m n → m ≤ max m n
left-≤-max zero n = z≤n
left-≤-max (suc m) zero = ≤-refl (suc m)
left-≤-max (suc m) (suc n) = s≤s (left-≤-max m n)

right-≤-max : ∀ m n → n ≤ max m n
right-≤-max zero n = ≤-refl n
right-≤-max (suc m) zero = z≤n
right-≤-max (suc m) (suc n) = s≤s (right-≤-max m n)

maximum : List Nat → Nat
maximum [] = zero
maximum (x ∷ xs) = max x (maximum xs)

below-maximum : ∀ {x} xs → x ∈ xs → x ≤ maximum xs
below-maximum (x ∷ xs) here = left-≤-max x (maximum xs)
below-maximum (y ∷ xs) (there inside) =
  ≤-trans (below-maximum xs inside) (right-≤-max y (maximum xs))

not-suc-≤ : ∀ n → ¬ (suc n ≤ n)
not-suc-≤ zero ()
not-suc-≤ (suc n) (s≤s below) = not-suc-≤ n below

past : ∀ xs → ¬ (suc (maximum xs) ∈ xs)
past xs inside = not-suc-≤ (maximum xs) (below-maximum xs inside)

------------------------------------------------------------------------
-- The choice

first-free : List Nat → List Nat → Nat
first-free-with : Nat → List Nat → List Nat → Bool → Nat

first-free [] used = suc (maximum used)
first-free (c ∷ cs) used = first-free-with c cs used (member c used)

first-free-with c cs used true = first-free cs used
first-free-with c cs used false = c

-- `fresh own used`: the binder's own name, then the bases.
fresh : Nat → List Nat → List Nat → Nat
fresh own bases used = first-free (own ∷ bases) used

free-first : ∀ candidates used → ¬ (first-free candidates used ∈ used)
free-first-with : ∀ c cs used (seen : Bool) → member c used ≡ seen →
                  ¬ (first-free-with c cs used seen ∈ used)

free-first [] used = past used
free-first (c ∷ cs) used = free-first-with c cs used (member c used) refl

free-first-with c cs used true seen = free-first cs used
free-first-with c cs used false seen = absent c used seen

fresh-is-free : ∀ own bases used → ¬ (fresh own bases used ∈ used)
fresh-is-free own bases used = free-first (own ∷ bases) used
