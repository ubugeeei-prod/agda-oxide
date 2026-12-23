{-# OPTIONS --safe --without-K #-}

module product_components where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

-- A withheld value: a key, with the number of variables where it was made.
record Withheld : Set where
  constructor withheld
  field
    key : ℕ
    scope : ℕ

data Shown : Set where
  whole : Withheld → Shown
  pi : Withheld → Withheld → Shown

-- The two components of a product, the second under the binder.
open-product : (scope domain result : ℕ) → Shown
open-product scope domain result =
  pi (withheld domain scope) (withheld result (suc scope))

-- A withheld value is only read where it was made.
read : {Value : Set} → (ℕ → Value) → ℕ → Withheld → Maybe Value
read store scope (withheld key made) with scope == made
... | true = just (store key)
... | false = nothing

same : ∀ n → (n == n) ≡ true
same zero = refl
same (suc n) = same n

larger : ∀ n → (n == suc n) ≡ false
larger zero = refl
larger (suc n) = larger n

module _ {Value : Set} (store : ℕ → Value) (scope domain result : ℕ) where

  -- The domain is read outside the binder, and the result under it.
  reads-domain : read store scope (withheld domain scope) ≡ just (store domain)
  reads-domain rewrite same scope = refl

  reads-result :
    read store (suc scope) (withheld result (suc scope)) ≡ just (store result)
  reads-result rewrite same scope = refl

  -- The result does not escape its binder.
  confined : read store scope (withheld result (suc scope)) ≡ nothing
  confined rewrite larger scope = refl
