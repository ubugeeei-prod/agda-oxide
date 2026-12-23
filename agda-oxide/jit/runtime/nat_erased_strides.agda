{-# OPTIONS --safe --without-K #-}

module nat_erased_strides where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_)

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

-- The parameter after [n] recursive calls that each subtract [step].
decreased : Nat → Nat → Nat → Nat
decreased start step zero = start
decreased start step (suc n) = decreased start step n - step

zero-minus : ∀ b → 0 - b ≡ 0
zero-minus zero = refl
zero-minus (suc _) = refl

minus-minus : ∀ a b c → (a - b) - c ≡ a - (b + c)
minus-minus a zero c = refl
minus-minus zero (suc b) c = zero-minus c
minus-minus (suc a) (suc b) c = minus-minus a b c

+-zero : ∀ n → n + 0 ≡ n
+-zero zero = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

-- So the parameter at any depth is one subtraction from its first value,
-- even where the subtractions reached zero on the way.
from-start : ∀ start step n → decreased start step n ≡ start - (n * step)
from-start start step zero = refl
from-start start step (suc n)
  rewrite from-start start step n
        | minus-minus start (n * step) step
        | +-comm (n * step) step = refl
