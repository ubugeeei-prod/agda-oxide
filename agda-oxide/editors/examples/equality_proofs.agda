-- Equality proofs: refl, sym, trans and cong.
--
-- `x ≡ y` has one constructor, `refl : x ≡ x`. A goal `a ≡ b` is solved
-- by `refl` when `a` and `b` compute to the same value. Otherwise, split
-- on a variable so that they do, or on a proof of an equation, which
-- unifies its two sides.

module equality_proofs where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- 1. Both sides compute to `4`: give `refl`.
twoPlusTwo : 2 + 2 ≡ 4
twoPlusTwo = ?

-- 2. `0 + n` computes to `n` by the first clause of `_+_`.
zeroLeft : (n : Nat) → 0 + n ≡ n
zeroLeft n = ?

-- 3. Symmetry: split on the proof `p`. Its two sides become the same
--    variable, and the goal becomes `x ≡ x`.
sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym p = {! p !}

-- 4. Transitivity: split on both proofs.
trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans p q = {! p q !}

-- 5. Congruence: equal arguments give equal results.
cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f p = {! p !}

-- 6. `n + 0` does not compute: `_+_` recurses on its first argument,
--    which is the variable `n`. Split on `n`; the `suc` case follows from
--    the recursive call under `cong suc`.
zeroRight : (n : Nat) → n + 0 ≡ n
zeroRight n = {! n !}

-- 7. Moving a successor out of the second argument, by induction on `m`.
sucRight : (m n : Nat) → m + suc n ≡ suc (m + n)
sucRight m n = {! m !}
