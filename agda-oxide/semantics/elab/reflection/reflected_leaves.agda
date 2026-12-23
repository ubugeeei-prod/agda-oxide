{-# OPTIONS --safe --without-K #-}

module reflected_leaves where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

module _ {Value : Set} where

  -- Contexts have the newest variable first.
  lookup : List Value → ℕ → Maybe Value
  lookup [] _ = nothing
  lookup (value ∷ _) zero = just value
  lookup (_ ∷ values) (suc index) = lookup values index

  -- The first [count] variables of a context, and none after its end.
  take : ℕ → List Value → List (Maybe Value)
  take zero _ = []
  take (suc count) [] = nothing ∷ take count []
  take (suc count) (value ∷ values) = just value ∷ take count values

  at : List (Maybe Value) → ℕ → Maybe Value
  at [] _ = nothing
  at (value ∷ _) zero = value
  at (_ ∷ values) (suc index) = at values index

  data _<_ : ℕ → ℕ → Set where
    z<s : ∀ {n} → zero < suc n
    s<s : ∀ {m n} → m < n → suc m < suc n

  -- A withheld term over [level] variables is read by index: each of its
  -- variables means what the index means where the term is unquoted, and a
  -- missing one has no meaning at all.
  by-index : ∀ level context index → index < level →
    at (take level context) index ≡ lookup context index
  by-index (suc level) [] zero _ = refl
  by-index (suc level) (_ ∷ _) zero _ = refl
  by-index (suc level) [] (suc index) (s<s below)
    rewrite by-index level [] index below = refl
  by-index (suc level) (_ ∷ context) (suc index) (s<s below) =
    by-index level context index below

-- The sort literal [n] is the universe with [n] successors.
data Level : Set where
  zero : Level
  suc : Level → Level

level : ℕ → Level
level zero = zero
level (suc count) = suc (level count)

value : Level → ℕ
value zero = zero
value (suc next) = suc (value next)

literal : ∀ count → value (level count) ≡ count
literal zero = refl
literal (suc count) rewrite literal count = refl
