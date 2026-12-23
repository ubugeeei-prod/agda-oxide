{-# OPTIONS --safe --without-K #-}

module metas_closed where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)

-- A finite dependency tree represents the code and captures inspected
-- at one instant. Reuse within this model refers to the same subtree.
-- A cycle or a missing body has no certificate.
data Dependency : Set where
  inert unknown pending : Dependency
  named : Dependency → Dependency
  both : Dependency → Dependency → Dependency

data Reaches : Dependency → Set where
  here : Reaches pending
  through : ∀ {x} → Reaches x → Reaches (named x)
  left : ∀ {x y} → Reaches x → Reaches (both x y)
  right : ∀ {x y} → Reaches y → Reaches (both x y)

_∧_ : Bool → Bool → Bool
true ∧ y = y
false ∧ _ = false

closed : ℕ → Dependency → Bool
closed zero _ = false
closed (suc _) inert = true
closed (suc _) unknown = false
closed (suc _) pending = false
closed (suc n) (named x) = closed n x
closed (suc n) (both x y) = closed n x ∧ closed n y

-- Regardless of the depth bound, no pending dependency is certified.
retain : ∀ {x} → Reaches x → ∀ n → closed n x ≡ false
retain _ zero = refl
retain here (suc n) = refl
retain (through reach) (suc n) = retain reach n
retain (left reach) (suc n) rewrite retain reach n = refl
retain (right {x} reach) (suc n) with closed n x
... | true = retain reach n
... | false = refl

shared : ∀ x n → closed n x ≡ true → closed (suc n) (both x x) ≡ true
shared x n eq rewrite eq = refl

-- Enlarging the depth allowance preserves every completed certificate.
extend : ∀ n extra x → closed n x ≡ true → closed (n + extra) x ≡ true
extend zero _ _ ()
extend (suc _) _ inert _ = refl
extend (suc _) _ unknown ()
extend (suc _) _ pending ()
extend (suc n) extra (named x) ok = extend n extra x ok
extend (suc n) extra (both x y) ok with closed n x in eq
... | true rewrite extend n extra x eq = extend n extra y ok
... | false with ok
...   | ()
