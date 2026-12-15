{-# OPTIONS --safe --without-K #-}

module expression_trees where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import expression_arguments using (+-suc)

-- Idiom brackets. ⦇ f a₁ … aₙ ⦈ is pure f <*> a₁ <*> … <*> aₙ, for whatever
-- pure and _<*>_ are in scope.

infixl 7 _·_ _⊛_

data Term : Set where
  atom : ℕ → Term
  _·_ : Term → Term → Term
  pure : Term → Term
  _⊛_ : Term → Term → Term

-- The head collects its arguments from the left.
idiom : Term → List Term → Term
idiom h [] = h
idiom h (a ∷ as) = idiom (h ⊛ a) as

bracket : Term → List Term → Term
bracket f as = idiom (pure f) as

apply : Term → List Term → Term
apply h [] = h
apply h (a ∷ as) = apply (h · a) as

-- Read pure as the identity and _⊛_ as application.
erase : Term → Term
erase (atom n) = atom n
erase (f · a) = erase f · erase a
erase (pure t) = erase t
erase (f ⊛ a) = erase f · erase a

erase-all : List Term → List Term
erase-all [] = []
erase-all (a ∷ as) = erase a ∷ erase-all as

erase-idiom : ∀ h as → erase (idiom h as) ≡ apply (erase h) (erase-all as)
erase-idiom h [] = refl
erase-idiom h (a ∷ as) = erase-idiom (h ⊛ a) as

-- In the identity idiom the brackets are plain application: the translation
-- adds nothing but the two operations.
bracket-identity : ∀ f as → erase (bracket f as) ≡ apply (erase f) (erase-all as)
bracket-identity f as = erase-idiom (pure f) as

-- One _⊛_ is used per argument.
stars : Term → ℕ
stars (atom n) = 0
stars (f · a) = 0
stars (pure t) = 0
stars (f ⊛ a) = suc (stars f)

length : List Term → ℕ
length [] = 0
length (a ∷ as) = suc (length as)

stars-idiom : ∀ h as → stars (idiom h as) ≡ length as + stars h
stars-idiom h [] = refl
stars-idiom h (a ∷ as)
  rewrite stars-idiom (h ⊛ a) as | +-suc (length as) (stars h) = refl

+-zero : ∀ n → n + 0 ≡ n
+-zero zero = refl
+-zero (suc n) rewrite +-zero n = refl

stars-bracket : ∀ f as → stars (bracket f as) ≡ length as
stars-bracket f as rewrite stars-idiom (pure f) as = +-zero (length as)
