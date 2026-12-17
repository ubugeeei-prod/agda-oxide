{-# OPTIONS --safe --without-K #-}

module definition_body where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A local signature can learn its datatype parameter from the enclosing
-- clause. The helper's own constructor pattern does not determine it.
data Witness (A : Set) : Set where
  witness : A → Witness A

Claim : {A : Set} → Witness A → Set
Claim value = ℕ

use-local : Witness ℕ → ℕ
use-local value = helper value zero
  where
  helper : ∀ value (claim : Claim value) → ℕ
  helper (witness _) claim = claim

use-local-β : use-local (witness zero) ≡ zero
use-local-β = refl

use-named : Witness ℕ → ℕ
use-named value = helper value zero
  module Named where
    helper : ∀ value (claim : Claim value) → ℕ
    helper (witness _) claim = claim

use-named-β : Named.helper (witness zero) (witness zero) zero ≡ zero
use-named-β = refl

-- A compiled point clause must justify every nested use of the same
-- recursor. The point rule for one layer suffices for any finite depth.
module NestedPoint {T A : Set} (node : T → T) (step : A → A)
                   (fold : T → A) (point : ∀ x → fold (node x) ≡ step (fold x)) where
  iter : ∀ {B : Set} → (B → B) → ℕ → B → B
  iter f zero x = x
  iter f (suc n) x = f (iter f n x)

  compose : ∀ {u v w} → u ≡ step v → v ≡ w → u ≡ step w
  compose refl refl = refl

  nested : ∀ n x → fold (iter node n x) ≡ iter step n (fold x)
  nested zero x = refl
  nested (suc n) x = compose (point (iter node n x)) (nested n x)

-- The implicit level in List Item is fixed by the later definition.
module MutualAlias where
  mutual
    Items = List Item
    Item = ℕ

  first : Items
  first = zero ∷ []

  first-β : first ≡ (zero ∷ [])
  first-β = refl
