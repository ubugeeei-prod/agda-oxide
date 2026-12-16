-- Where proof search stops, and why.
--
-- Auto searches a bounded space of expressions built from the context,
-- constructors and definitions in scope. It does not split cases, does
-- not do induction, and does not invent lemmas. When it finds nothing,
-- that is not a proof that the goal is impossible. Each hole below is a
-- goal on which auto finds nothing; the comment says what is missing.

module auto_limits where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

+-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

-- 1. Needs induction: `n + 0` does not compute for a variable `n`.
--    Split on `n` and use the recursive call with `cong suc`.
+-identityʳ : (n : Nat) → n + 0 ≡ n
+-identityʳ n = ?

-- 2. Needs a case split: there is no expression of type `B ⊎ A` in the
--    context without looking inside `s`.
⊎-swap : {A B : Set} → A ⊎ B → B ⊎ A
⊎-swap s = ?

-- 3. Excluded middle, `A ⊎ (A → ⊥)`, has no proof in Agda for an
--    arbitrary `A`: no search could find one. Its double negation does,
--    but the proof uses the hypothesis `k` twice, deeper than the search
--    goes: `k (inr (λ a → k (inl a)))`.
¬¬-excludedMiddle : (A : Set) → ((A ⊎ (A → ⊥)) → ⊥) → ⊥
¬¬-excludedMiddle A k = ?

-- 4. Needs a split on the proof: the goal's sides are different
--    variables until `p` is `refl`.
sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym p = ?

-- 5. Needs induction and lemmas together: `+-comm` follows from
--    `+-identityʳ` and `+-suc` by induction on `m`, but auto neither
--    splits nor recurses.
+-comm : (m n : Nat) → m + n ≡ n + m
+-comm m n = ?
