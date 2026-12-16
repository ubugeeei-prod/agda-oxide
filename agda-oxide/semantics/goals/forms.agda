{-# OPTIONS --safe --without-K #-}

module forms where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A model of the pattern variables a case split writes for a constructor:
-- its telescope's explicit binders after the datatype's parameters, at
-- most one per field. goals_test.ml and the command tests check the
-- native forms; this model does not prove them.

data Visibility : Set where
  explicit hidden : Visibility

record Binder (Name : Set) : Set where
  constructor binder
  field
    name : Name
    visibility : Visibility

module Fields {Name : Set} where

  explicit-names : List (Binder Name) → List Name
  explicit-names [] = []
  explicit-names (binder n explicit ∷ bs) = n ∷ explicit-names bs
  explicit-names (binder n hidden ∷ bs) = explicit-names bs

  drop : Nat → List (Binder Name) → List (Binder Name)
  drop zero bs = bs
  drop (suc k) [] = []
  drop (suc k) (_ ∷ bs) = drop k bs

  take : Nat → List (Binder Name) → List (Binder Name)
  take zero bs = []
  take (suc k) [] = []
  take (suc k) (b ∷ bs) = b ∷ take k bs

  field-names : Nat → Nat → List (Binder Name) → List Name
  field-names parameters fields telescope =
    explicit-names (take fields (drop parameters telescope))

  length : {A : Set} → List A → Nat
  length [] = zero
  length (_ ∷ xs) = suc (length xs)

  _≤_ : Nat → Nat → Bool
  zero ≤ n = true
  suc m ≤ zero = false
  suc m ≤ suc n = m ≤ n

  ≤-suc : ∀ m n → (m ≤ n) ≡ true → (m ≤ suc n) ≡ true
  ≤-suc zero n p = refl
  ≤-suc (suc m) zero ()
  ≤-suc (suc m) (suc n) p = ≤-suc m n p

  explicit-bound : ∀ bs → (length (explicit-names bs) ≤ length bs) ≡ true
  explicit-bound [] = refl
  explicit-bound (binder n explicit ∷ bs) = explicit-bound bs
  explicit-bound (binder n hidden ∷ bs) =
    ≤-suc (length (explicit-names bs)) (length bs) (explicit-bound bs)

  take-bound : ∀ k bs → (length (take k bs) ≤ k) ≡ true
  take-bound zero bs = refl
  take-bound (suc k) [] = refl
  take-bound (suc k) (b ∷ bs) = take-bound k bs

  ≤-trans : ∀ a b c → (a ≤ b) ≡ true → (b ≤ c) ≡ true → (a ≤ c) ≡ true
  ≤-trans zero b c p q = refl
  ≤-trans (suc a) zero c () q
  ≤-trans (suc a) (suc b) zero p ()
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  -- A constructor binds at most one pattern variable per field.
  at-most-fields : ∀ parameters fields telescope →
                   (length (field-names parameters fields telescope) ≤ fields) ≡ true
  at-most-fields parameters fields telescope =
    ≤-trans (length (field-names parameters fields telescope))
      (length (take fields (drop parameters telescope))) fields
      (explicit-bound (take fields (drop parameters telescope)))
      (take-bound fields (drop parameters telescope))
