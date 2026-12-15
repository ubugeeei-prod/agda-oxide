module divide_and_conquer where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Divide and conquer splits a problem into smaller ones of the same kind,
-- solves them recursively, and combines the answers.
--
--   1. Exponentiation by squaring. To compute xⁿ, solve the half-size
--      problem x^(n/2) once and combine it with one multiplication.
--      Recursion follows the binary digits of n, so it is structural and
--      takes a logarithmic number of steps.
--   2. Polynomial evaluation by splitting the coefficients into those of
--      even and odd degree: p(x) = pₑ(x²) + x · pₒ(x²). This is the divide
--      step of the fast Fourier transform. Both halves are evaluated at the
--      same point x², which is what lets the FFT share work across the
--      roots of unity. Only the step and its correctness are shown here;
--      the naturals have no roots of unity, so there is no FFT speed-up.

------------------------------------------------------------------------
-- Part 1. Exponentiation by squaring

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

------------------------------------------------------------------------
-- Part 2. Polynomial evaluation, divided by parity

-- More arithmetic: commutativity of both operations.
+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

*-zeroʳ : ∀ n → n * 0 ≡ 0
*-zeroʳ zero    = refl
*-zeroʳ (suc n) = *-zeroʳ n

*-suc : ∀ m n → m * suc n ≡ m + m * n
*-suc zero    n = refl
*-suc (suc m) n =
  cong suc (trans (cong (n +_) (*-suc m n))
    (trans (sym (+-assoc n m (m * n)))
      (trans (cong (_+ m * n) (+-comm n m)) (+-assoc m n (m * n)))))

*-comm : ∀ m n → m * n ≡ n * m
*-comm zero    n = sym (*-zeroʳ n)
*-comm (suc m) n = trans (cong (n +_) (*-comm m n)) (sym (*-suc n m))

*-distribˡ : ∀ m n p → m * (n + p) ≡ m * n + m * p
*-distribˡ m n p =
  trans (*-comm m (n + p))
    (trans (*-distribʳ n p m) (cong₂ _+_ (*-comm n m) (*-comm p m)))
  where
    cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
    cong₂ f refl refl = refl

-- A polynomial is its list of coefficients, constant term first.
-- Horner's rule evaluates it with one multiplication per coefficient.
eval : List Nat → Nat → Nat
eval []       x = 0
eval (a ∷ as) x = a + x * eval as x

-- The textbook definition, Σ aᵢ · xⁱ, agrees with Horner's rule.
terms : List Nat → Nat → Nat → Nat
terms []       x i = 0
terms (a ∷ as) x i = a * x ^ i + terms as x (suc i)

terms-eval : ∀ as x i → terms as x i ≡ x ^ i * eval as x
terms-eval []       x i = sym (*-zeroʳ (x ^ i))
terms-eval (a ∷ as) x i =
  trans (cong (a * x ^ i +_) (terms-eval as x (suc i)))
    (trans (cong (_+ x * x ^ i * eval as x) (*-comm a (x ^ i)))
      (trans (cong (x ^ i * a +_)
               (trans (cong (_* eval as x) (*-comm x (x ^ i)))
                      (*-assoc (x ^ i) x (eval as x))))
        (sym (*-distribˡ (x ^ i) a (x * eval as x)))))

eval-terms : ∀ as x → terms as x 0 ≡ eval as x
eval-terms as x = trans (terms-eval as x 0) (+-identityʳ (eval as x))

-- The coefficients of even and of odd degree.
evens odds : List Nat → List Nat
evens []       = []
evens (a ∷ as) = a ∷ odds as
odds  []       = []
odds  (a ∷ as) = evens as

-- The divide step: p(x) = pₑ(x²) + x · pₒ(x²).
split-eval : ∀ as x → eval as x ≡ eval (evens as) (x * x) + x * eval (odds as) (x * x)
split-eval []       x = sym (*-zeroʳ x)
split-eval (a ∷ as) x =
  trans (cong (λ v → a + x * v) (split-eval as x))
    (trans (cong (a +_) (*-distribˡ x pe (x * po)))
      (trans (cong (λ v → a + (x * pe + v)) (sym (*-assoc x x po)))
        (trans (sym (+-assoc a (x * pe) (x * x * po)))
          (trans (cong (_+ x * x * po) (+-comm a (x * pe)))
            (trans (+-assoc (x * pe) a (x * x * po))
              (+-comm (x * pe) (a + x * x * po)))))))
  where
    pe = eval (evens as) (x * x)
    po = eval (odds as) (x * x)

-- The recursion halves the number of coefficients, so it terminates by
-- well-founded recursion on the length.
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

data Acc (n : Nat) : Set where
  acc : (∀ {m} → m < n → Acc m) → Acc n

<-wf : ∀ n → Acc n
<-wf n = acc (go n)
  where
    go : ∀ n {m} → m < n → Acc m
    go (suc n) (s≤s m≤n) = acc (λ k<m → go n (≤-trans k<m m≤n))

length : List Nat → Nat
length []       = 0
length (_ ∷ as) = suc (length as)

evens-length : ∀ as → length (evens as) ≤ length as
odds-length  : ∀ as → length (odds as) ≤ length as
evens-length []       = z≤n
evens-length (a ∷ as) = s≤s (odds-length as)
odds-length  []       = z≤n
odds-length  (a ∷ as) = ≤-step (evens-length as)

-- Constants are their own value; longer polynomials are divided.
evalDC : (as : List Nat) → Acc (length as) → Nat → Nat
evalDC []           _        x = 0
evalDC (a ∷ [])     _        x = a
evalDC (a ∷ b ∷ as) (acc rs) x =
  evalDC (a ∷ evens as) (rs (s≤s (s≤s (evens-length as)))) (x * x)
  + x * evalDC (b ∷ odds as) (rs (s≤s (s≤s (odds-length as)))) (x * x)

evalDC-correct : ∀ as a x → evalDC as a x ≡ eval as x
evalDC-correct []           _        x = refl
evalDC-correct (a ∷ [])     _        x = sym (trans (cong (a +_) (*-zeroʳ x)) (+-identityʳ a))
evalDC-correct (a ∷ b ∷ as) (acc rs) x =
  trans (cong₂ (λ e o → e + x * o)
           (evalDC-correct (a ∷ evens as) _ (x * x))
           (evalDC-correct (b ∷ odds as) _ (x * x)))
        (sym (split-eval (a ∷ b ∷ as) x))
  where
    cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
    cong₂ f refl refl = refl

polynomial : List Nat → Nat → Nat
polynomial as x = evalDC as (<-wf (length as)) x

polynomial-correct : ∀ as x → polynomial as x ≡ eval as x
polynomial-correct as x = evalDC-correct as _ x

-- 1 + 2x + 3x² + 4x³ at x = 10.
digits : polynomial (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) 10 ≡ 4321
digits = refl
