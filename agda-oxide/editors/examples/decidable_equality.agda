-- Decidable equality.
--
-- `Dec P` holds either a proof of `P` (`yes`) or a proof that `P` is
-- impossible (`no`). Deciding equality of natural numbers is a recursive
-- function that also proves its answer right.

module decidable_equality where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : ¬ P → Dec P

-- 1. Different constructors are never equal: split on the proof.
true≢false : ¬ (true ≡ false)
true≢false p = {! p !}

-- 2. Booleans: split on both, then answer each of the four cases.
_≟B_ : (a b : Bool) → Dec (a ≡ b)
a ≟B b = {! a b !}

-- 3. `suc` is injective.
suc-injective : {m n : Nat} → suc m ≡ suc n → m ≡ n
suc-injective p = {! p !}

-- 4. Naturals: when both are successors, ask the recursive call and use
--    `with` to look at its answer.
_≟_ : (m n : Nat) → Dec (m ≡ n)
zero ≟ zero = yes refl
zero ≟ suc n = no (λ ())
suc m ≟ zero = no (λ ())
suc m ≟ suc n with m ≟ n
... | yes refl = ?
... | no different = no (λ p → {! !})
