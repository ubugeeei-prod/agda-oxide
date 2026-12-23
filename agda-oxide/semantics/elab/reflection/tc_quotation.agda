{-# OPTIONS --safe --without-K #-}

module tc_quotation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- A plain clause binds its arguments and has one body.
data Clause (A : Set) : ℕ → Set where
  body : (List A → A) → Clause A zero
  bind : ∀ {n} → Clause A n → Clause A (suc n)

data Normal (A : Set) : ℕ → Set where
  value : A → Normal A zero
  lambda : ∀ {n} → (A → Normal A n) → Normal A (suc n)

data Vec (A : Set) : ℕ → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

infixr 5 _∷_

module _ {A : Set} where

  -- [expand]: abstract the binders that no argument supplies.
  expand : ∀ {n} → List A → Clause A n → Normal A n
  expand env (body f) = value (f env)
  expand env (bind clause) = lambda λ x → expand (x ∷ env) clause

  apply : ∀ {n} → Normal A n → Vec A n → A
  apply (value x) [] = x
  apply (lambda f) (x ∷ xs) = apply (f x) xs

  -- [supply] with every argument at hand.
  run : ∀ {n} → List A → Clause A n → Vec A n → A
  run env (body f) [] = f env
  run env (bind clause) (x ∷ xs) = run (x ∷ env) clause xs

  -- The lambdas of a definition that waits for arguments compute what the
  -- definition does once they arrive.
  expand-runs : ∀ {n} env (clause : Clause A n) xs →
    apply (expand env clause) xs ≡ run env clause xs
  expand-runs env (body f) [] = refl
  expand-runs env (bind clause) (x ∷ xs) = expand-runs (x ∷ env) clause xs
