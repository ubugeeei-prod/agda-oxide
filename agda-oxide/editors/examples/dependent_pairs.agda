-- Dependent pairs: Σ types.
--
-- A value of `Σ A B` is a pair `a , b` whose second component's type
-- `B a` depends on the first component. Read `Σ Nat (λ n → P n)` as
-- "there is a natural number n with P n": the pair is the witness and the
-- evidence.

module dependent_pairs where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- 1. A witness and its evidence: which number added to itself is 4?
--    Give `2 , refl`, or ask auto.
half : Σ Nat (λ n → n + n ≡ 4)
half = ?

-- 2. The first projection `fst` forgets the evidence.
witness : Σ Nat (λ n → n + n ≡ 4) → Nat
witness p = ?

-- 3. Every number has a successor. The goal mentions the variable `n`.
hasSuccessor : (n : Nat) → Σ Nat (λ m → m ≡ suc n)
hasSuccessor n = ?

-- 4. Split a pair into its components: case split on `p` writes
--    the pattern `(a , b)`.
swap : {A B : Set} → Σ A (λ _ → B) → Σ B (λ _ → A)
swap p = {! p !}
