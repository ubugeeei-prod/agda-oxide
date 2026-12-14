module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Divide and conquer: exponentiation by squaring. To compute xⁿ, solve the
-- half-size problem x^(n/2) once and combine it with one multiplication.
-- Recursion follows the binary digits of n, so it is structural and takes
-- a logarithmic number of steps.

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- The specification: naive repeated multiplication.
_^_ : Nat → Nat → Nat
x ^ zero  = 1
x ^ suc n = x * x ^ n

infixr 8 _^_

-- Binary numerals, least significant digit outermost: (b O) is 2b, (b I) is 2b+1.
data Bin : Set where
  ⟨⟩ : Bin
  _O _I : Bin → Bin

toNat : Bin → Nat
toNat ⟨⟩    = 0
toNat (b O) = toNat b + toNat b
toNat (b I) = suc (toNat b + toNat b)

inc : Bin → Bin
inc ⟨⟩    = ⟨⟩ I
inc (b O) = b I
inc (b I) = inc b O

fromNat : Nat → Bin
fromNat zero    = ⟨⟩
fromNat (suc n) = inc (fromNat n)

square : Nat → Nat
square h = h * h

-- The algorithm: one recursive call per binary digit.
fast : Nat → Bin → Nat
fast x ⟨⟩    = 1
fast x (b O) = square (fast x b)
fast x (b I) = x * square (fast x b)

-- Arithmetic facts used by the proof.
+-identityʳ : ∀ n → n + 0 ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

*-distribʳ : ∀ m n p → (m + n) * p ≡ m * p + n * p
*-distribʳ zero    n p = refl
*-distribʳ (suc m) n p =
  trans (cong (p +_) (*-distribʳ m n p)) (sym (+-assoc p (m * p) (n * p)))

*-assoc : ∀ m n p → (m * n) * p ≡ m * (n * p)
*-assoc zero    n p = refl
*-assoc (suc m) n p = trans (*-distribʳ n (m * n) p) (cong (n * p +_) (*-assoc m n p))

-- Exponents add: the step that lets the halves be combined.
^-+ : ∀ x m n → x ^ (m + n) ≡ x ^ m * x ^ n
^-+ x zero    n = sym (+-identityʳ (x ^ n))
^-+ x (suc m) n = trans (cong (x *_) (^-+ x m n)) (sym (*-assoc x (x ^ m) (x ^ n)))

-- Correctness against the specification, by induction on the digits.
fast-correct : ∀ x b → fast x b ≡ x ^ toNat b
fast-correct x ⟨⟩    = refl
fast-correct x (b O) =
  trans (cong square (fast-correct x b)) (sym (^-+ x (toNat b) (toNat b)))
fast-correct x (b I) =
  cong (x *_) (trans (cong square (fast-correct x b)) (sym (^-+ x (toNat b) (toNat b))))

-- Binary numerals represent every natural number.
inc-correct : ∀ b → toNat (inc b) ≡ suc (toNat b)
inc-correct ⟨⟩    = refl
inc-correct (b O) = refl
inc-correct (b I) rewrite inc-correct b = cong suc (+-suc (toNat b) (toNat b))

toNat-fromNat : ∀ n → toNat (fromNat n) ≡ n
toNat-fromNat zero    = refl
toNat-fromNat (suc n) = trans (inc-correct (fromNat n)) (cong suc (toNat-fromNat n))

-- The fast power agrees with the naive one on every natural number.
power : Nat → Nat → Nat
power x n = fast x (fromNat n)

power-correct : ∀ x n → power x n ≡ x ^ n
power-correct x n = trans (fast-correct x (fromNat n)) (cong (x ^_) (toNat-fromNat n))

kibi : power 2 10 ≡ 1024
kibi = refl
