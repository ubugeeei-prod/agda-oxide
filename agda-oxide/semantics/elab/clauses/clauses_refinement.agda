{-# OPTIONS --safe --without-K #-}

module clauses_refinement where

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)

module RepeatedAfterRefinement where
  forced : ∀ m n → m ≡ zero → n ≡ zero → ℕ
  forced x x refl refl = x

  forced-β : forced zero zero refl refl ≡ zero
  forced-β = refl

  record One : Set where
    constructor star

  same : One → One → One
  same x x = x

  same-β : (x y : One) → same x y ≡ star
  same-β x y = refl

module AliasedEvidence where
  data Empty : Set where

  Positive : ℕ → Set
  Positive zero = Empty
  Positive (suc _) = ⊤

  record NonZero (n : ℕ) : Set where
    field positive : Positive n

  record Multiple (m n : ℕ) : Set where
    constructor multiple
    field
      factor : ℕ
      equation : n ≡ factor * m

  -- A zero factor would force n to zero through the equation field.
  preceding-factor : ∀ {n m} → .{{_ : NonZero n}} → Multiple m n → ℕ
  preceding-factor {.(suc q * m)} {m} (multiple (suc q) refl) = q

  factor-value : preceding-factor {6} {2} {{record {}}} (multiple 3 refl) ≡ 2
  factor-value = refl

record Pair : Set where
  constructor pair
  field first second : ℕ

using-pair : ℕ → ℕ
using-pair n using pair x y ← pair n (suc zero) | total ← x + y = total

using-pair-β : using-pair (suc zero) ≡ suc (suc zero)
using-pair-β = refl

data At : ℕ → Set where
  at : (k : ℕ) → At k

forced-name : ∀ {k} → At k → At k → ℕ
forced-name (at k) (at k) = k

forced-name-β : forced-name (at zero) (at zero) ≡ zero
forced-name-β = refl

module TrailingArguments where
  combine : ℕ → ℕ → ℕ
  combine x zero = x
  combine = λ x y → x + (y + y)

  -- Both arguments reach the shorter clause in telescope order.
  combine-β : combine 3 4 ≡ 11
  combine-β = refl

  certify : (n m : ℕ) → m ≡ m
  certify n zero = refl
  certify n = λ m → refl

  certify-β : certify 3 4 ≡ refl
  certify-β = refl

private
  variable
    A : Set

-- A case tree addresses the arguments and constructor fields it has bound by
-- slot. The environment is a list with the newest slot first; a split puts a
-- constructor's fields in front of it.

infixr 5 _++_

_++_ : List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

size : List A → ℕ
size [] = 0
size (_ ∷ xs) = suc (size xs)

infix 5 _⟨_⟩

_⟨_⟩ : List A → ℕ → Maybe A
[] ⟨ i ⟩ = nothing
(x ∷ xs) ⟨ zero ⟩ = just x
(x ∷ xs) ⟨ suc i ⟩ = xs ⟨ i ⟩

-- The fields of the matched constructor are found in front …
fields-first : ∀ (fs ρ : List A) i v → fs ⟨ i ⟩ ≡ just v → (fs ++ ρ) ⟨ i ⟩ ≡ just v
fields-first (f ∷ fs) ρ zero v p = p
fields-first (f ∷ fs) ρ (suc i) v p = fields-first fs ρ i v p

-- … and every slot bound earlier is where it was, shifted by their number:
-- a leaf's body can still name every variable bound on the way to it.
earlier-shifted : ∀ (fs ρ : List A) i → (fs ++ ρ) ⟨ size fs + i ⟩ ≡ ρ ⟨ i ⟩
earlier-shifted [] ρ i = refl
earlier-shifted (f ∷ fs) ρ i = earlier-shifted fs ρ i

-- A split grows the environment by the number of fields, so the slot numbers
-- assigned during elaboration are the ones the tree finds when it runs.
size-++ : ∀ (fs ρ : List A) → size (fs ++ ρ) ≡ size fs + size ρ
size-++ [] ρ = refl
size-++ (f ∷ fs) ρ rewrite size-++ fs ρ = refl

-- A constructor without fields leaves the environment as it was.
no-fields : ∀ (ρ : List A) → [] ++ ρ ≡ ρ
no-fields ρ = refl
