{-# OPTIONS --safe --without-K #-}

module termination_compare where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A recursive call is accepted when an argument is a proper part of the
-- caller's pattern. On ℕ, "proper part" is the usual strict order, and the
-- reason this is enough is that the order is well-founded.

infix 4 _<_

data _<_ : ℕ → ℕ → Set where
  <-base : ∀ {n} → n < suc n
  <-step : ∀ {m n} → m < n → m < suc n

-- A field of a constructor is a proper part of the constructed value.
field<constructor : ∀ n → n < suc n
field<constructor n = <-base

-- A part of a part is a part.
<-trans : ∀ {l m n} → l < m → m < n → l < n
<-trans p <-base = <-step p
<-trans p (<-step q) = <-step (<-trans p q)

-- Matching deeper gives a smaller argument still.
deeper : ∀ n → n < suc (suc n)
deeper n = <-step <-base

-- Accessibility: every chain of proper parts below x is finite.
data Acc (x : ℕ) : Set where
  acc : (∀ y → y < x → Acc y) → Acc x

-- Nothing is a proper part of zero.
below-zero : ∀ y → y < zero → Acc y
below-zero y ()

-- Everything below suc n is n or below n.
below-suc : ∀ n → Acc n → ∀ y → y < suc n → Acc y
below-suc n a .n <-base = a
below-suc n (acc below) y (<-step p) = below y p

-- The order is well-founded, so recursion on proper parts terminates.
<-wf : ∀ n → Acc n
<-wf zero = acc below-zero
<-wf (suc n) = acc (below-suc n (<-wf n))

-- Recursion along the order: a function may call itself on smaller arguments.
recurse : (P : ℕ → Set) → (∀ x → (∀ y → y < x → P y) → P x) → ∀ x → Acc x → P x
recurse P step x (acc below) = step x (λ y p → recurse P step y (below y p))

fix : (P : ℕ → Set) → (∀ x → (∀ y → y < x → P y) → P x) → ∀ x → P x
fix P step x = recurse P step x (<-wf x)

-- Eta makes a pair of projections the variable itself, so a comparison that
-- identifies them relates equal values and keeps every proper part.
module ExpandedVariable where
  open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

  expanded : {A : Set} {B : A → Set} (x : Σ A B) → (fst x , snd x) ≡ x
  expanded x = refl

  part : {A : Set} {B : A → Set} (Part : Σ A B → Set) (x : Σ A B)
    → Part x → Part (fst x , snd x)
  part Part x p = p

-- The analysis of whole call graphs is specified in lib/size_change. The
-- native comparison works on values of every datatype, not only ℕ.

module ProjectionDescent where
  record More : Set
  data Many : Set

  record More where
    inductive
    constructor more
    field
      first : ℕ
      rest : Many

  data Many where
    done : Many
    next : More → Many
  open More using (rest)

  -- Taking the record field preserves size. The next pattern supplies the
  -- strict edge of the mutual recursion.
  count-more : More → ℕ
  count-many : Many → ℕ
  count-more xs = suc (count-many (xs .rest))
  count-many done = zero
  count-many (next xs) = count-more xs

  two : count-many (next (more zero (next (more zero done)))) ≡ 2
  two = refl
