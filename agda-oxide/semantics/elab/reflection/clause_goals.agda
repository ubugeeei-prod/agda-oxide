{-# OPTIONS --safe --without-K #-}

module clause_goals where

open import Agda.Builtin.Equality using (_≡_; refl)

-- The goal of a clause is read from the signature of its function: the
-- arguments of the clause instantiate a prefix of the telescope, and what
-- remains gives the next domain or the result.
data Telescope : Set₁ where
  result : Set → Telescope
  _▷_ : (A : Set) → (A → Telescope) → Telescope

Function : Telescope → Set
Function (result A) = A
Function (A ▷ rest) = (x : A) → Function (rest x)

-- [Prefix T U]: arguments for the start of T that leave the telescope U.
data Prefix : Telescope → Telescope → Set₁ where
  [] : ∀ {T} → Prefix T T
  _∷_ : ∀ {A rest U} (x : A) → Prefix (rest x) U → Prefix (A ▷ rest) U

apply : ∀ {T U} → Function T → Prefix T U → Function U
apply f [] = f
apply f (x ∷ xs) = apply (f x) xs

_++_ : ∀ {T U V} → Prefix T U → Prefix U V → Prefix T V
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- The arguments of an enclosing call and those that the clause adds can be
-- supplied in two steps, as for a generated function.
apply-++ : ∀ {T U V} (f : Function T) (xs : Prefix T U) (ys : Prefix U V) →
  apply f (xs ++ ys) ≡ apply (apply f xs) ys
apply-++ f [] ys = refl
apply-++ f (x ∷ xs) ys = apply-++ (f x) xs ys

-- When the remaining telescope starts with a domain, the partial
-- application takes exactly an argument of that domain.
next : ∀ {T A rest} (f : Function T) (xs : Prefix T (A ▷ rest)) (x : A) →
  apply f (xs ++ (x ∷ [])) ≡ apply f xs x
next f xs x = apply-++ f xs (x ∷ [])
