{-# OPTIONS --safe --without-K #-}

module erase_terms where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _==_)
open import erase_classify using (cong)

------------------------------------------------------------------------
-- Natural numbers in JavaScript

-- A builtin natural is a number, or a bigint beyond 2⁵³ − 1 (decision
-- 1397): zero is 0, suc n is $suc(n), and a split tests n === 0 and binds
-- $pred(n). The split selects the clause that pattern matching selects.

split : {A : Set} → Nat → A → (Nat → A) → A
split zero z s = z
split (suc n) z s = s n

if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

emitted-split : {A : Set} → Nat → A → (Nat → A) → A
emitted-split n z s = if n == 0 then z else s (n - 1)

emitted-split-correct : {A : Set} (n : Nat) (z : A) (s : Nat → A) →
                        emitted-split n z s ≡ split n z s
emitted-split-correct zero z s = refl
emitted-split-correct (suc n) z s = cong s (minus-one n)
  where
    minus-one : (k : Nat) → (suc k - 1) ≡ k
    minus-one zero = refl
    minus-one (suc k) = refl

successor : (n : Nat) → n + 1 ≡ suc n
successor zero = refl
successor (suc n) = cong suc (successor n)

------------------------------------------------------------------------
-- Self tail calls as loops

-- A self call in tail position replaces the parameters and restarts the
-- body. Running the loop for the call's fuel gives the recursive
-- definition's result.

triangle : Nat → Nat → Nat
triangle zero acc = acc
triangle (suc n) acc = triangle n (acc + suc n)

loop : Nat → Nat → Nat → Nat
loop zero n acc = acc
loop (suc fuel) zero acc = acc
loop (suc fuel) (suc n) acc = loop fuel n (acc + suc n)

loop-correct : ∀ fuel n acc → n ≡ fuel → loop (suc fuel) n acc ≡ triangle n acc
loop-correct zero zero acc refl = refl
loop-correct (suc fuel) (suc n) acc refl = loop-correct fuel n (acc + suc n) refl
loop-correct zero (suc n) acc ()
loop-correct (suc fuel) zero acc ()
