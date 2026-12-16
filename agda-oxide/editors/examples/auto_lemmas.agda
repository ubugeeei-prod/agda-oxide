-- Proof search with lemmas in scope.
--
-- Auto also tries the definitions in scope whose result fits the goal, so
-- a lemma proved once is found again wherever it applies. The lemmas
-- below are proved by induction; the holes after them only need the right
-- lemma at the right arguments, and auto supplies both.

module auto_lemmas where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

+-identityʳ : (n : Nat) → n + 0 ≡ n
+-identityʳ zero = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : (m n : Nat) → m + n ≡ n + m
+-comm zero n = sym (+-identityʳ n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

-- 1. A lemma at the goal's own arguments: `+-identityʳ k`.
rightUnit : (k : Nat) → k + 0 ≡ k
rightUnit k = ?

-- 2. The same lemma at a compound argument.
rightUnit₂ : (a b : Nat) → (a + b) + 0 ≡ a + b
rightUnit₂ a b = ?

-- 3. A lemma read backwards needs `sym`.
sucOutside : (m n : Nat) → suc (m + n) ≡ m + suc n
sucOutside m n = ?

-- 4. Commutativity at swapped arguments.
swapSum : (x y : Nat) → y + x ≡ x + y
swapSum x y = ?

-- 5. A lemma under a function: `cong suc` around commutativity.
sucSwap : (x y : Nat) → suc (x + y) ≡ suc (y + x)
sucSwap x y = ?

-- 6. This looks like two steps, `+-suc` and then commutativity, but
--    `suc n + m` computes to `suc (n + m)`: one lemma at the right
--    arguments is enough. Agda's auto finds none of these without hints.
twoSteps : (m n : Nat) → m + suc n ≡ suc (n + m)
twoSteps m n = ?
