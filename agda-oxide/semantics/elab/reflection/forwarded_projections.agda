{-# OPTIONS --safe --without-K #-}

module forwarded_projections where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)

-- The variables of a parameter prefix, by de Bruijn index.
binders : ℕ → List ℕ
binders zero = []
binders (suc n) = n ∷ binders n

are-binders : ℕ → List ℕ → Bool
are-binders zero [] = true
are-binders zero (_ ∷ _) = false
are-binders (suc n) [] = false
are-binders (suc n) (index ∷ rest) with index == n
... | true = are-binders n rest
... | false = false

equal : ∀ m n → (m == n) ≡ true → m ≡ n
equal zero zero _ = refl
equal (suc m) (suc n) same rewrite equal m n same = refl

-- The check accepts exactly the parameters in order.
sound : ∀ n indices → are-binders n indices ≡ true → indices ≡ binders n
sound zero [] _ = refl
sound (suc n) (index ∷ rest) accepted with index == n in same
... | true rewrite equal index n same | sound n rest accepted = refl

-- A function that only permutes the arguments after the record is the field
-- with those arguments permuted.
record Order (A : Set) : Set₁ where
  field rel : A → A → Set

flip : {A : Set} → Order A → A → A → Set
flip order a b = Order.rel order b a

forwarded : ∀ {A : Set} (order : Order A) a b →
  flip order a b ≡ Order.rel order b a
forwarded order a b = refl
