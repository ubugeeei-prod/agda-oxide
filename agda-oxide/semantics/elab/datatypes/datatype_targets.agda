{-# OPTIONS --safe --without-K #-}

module datatype_targets where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc; _+_)

-- A constructor's type after forcing: function types around a result that is
-- the datatype, or iterated paths ending in it.
data Result : Set where
  datatype : Result
  path : Result → Result

data Type : Set where
  function : Type → Type
  result : Result → Type

-- Levels count bound variables: fields first, and then the coordinates that
-- opening a path adds.
opened : Nat → Result → Nat
opened level datatype = level
opened level (path family) = opened (suc level) family

limit : Nat → Type → Nat
limit level (function type) = limit (suc level) type
limit level (result _) = level

fields : Type → Nat
fields (function type) = suc (fields type)
fields (result _) = 0

+-suc : ∀ m n → suc (m + n) ≡ m + suc n
+-suc 0 n = refl
+-suc (suc m) n rewrite +-suc m n = refl

+-zero : ∀ n → n ≡ n + 0
+-zero 0 = refl
+-zero (suc n) = cong-suc (+-zero n)
  where
  cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
  cong-suc refl = refl

-- The slots from the parameters up to the limit are exactly the fields, so
-- the checker need not count fields apart from levels.
limit-counts-fields : ∀ level type → limit level type ≡ level + fields type
limit-counts-fields level (function type)
  rewrite limit-counts-fields (suc level) type = +-suc level (fields type)
limit-counts-fields level (result _) = +-zero level

-- An index is fixed when each variable it uses is below the limit. Opening
-- coordinates never lowers the level, so no coordinate is a field.
data _≤_ : Nat → Nat → Set where
  same : ∀ {n} → n ≤ n
  later : ∀ {m n} → suc m ≤ n → m ≤ n

coordinates-follow-fields : ∀ level r → level ≤ opened level r
coordinates-follow-fields level datatype = same
coordinates-follow-fields level (path family) =
  later (coordinates-follow-fields (suc level) family)
