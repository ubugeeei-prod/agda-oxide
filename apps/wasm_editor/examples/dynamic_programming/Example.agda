module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Dynamic programming replaces a recursion that recomputes subproblems by
-- a table built bottom-up. Each table is proved equal to the recurrence.

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

------------------------------------------------------------------------
-- Fibonacci: the naive recurrence makes an exponential number of calls.

fib : Nat → Nat
fib 0             = 0
fib 1             = 1
fib (suc (suc n)) = fib n + fib (suc n)

-- The table keeps only the last two entries, so n steps suffice.
step : Nat × Nat → Nat × Nat
step (a , b) = b , a + b

iterate : Nat → Nat × Nat → Nat × Nat
iterate zero    p = p
iterate (suc n) p = step (iterate n p)

table : Nat → Nat × Nat
table n = iterate n (0 , 1)

fst : Nat × Nat → Nat
fst (a , _) = a

-- Invariant: after n steps the window holds fib n and fib (n + 1).
table-correct : ∀ n → table n ≡ (fib n , fib (suc n))
table-correct zero    = refl
table-correct (suc n) = cong step (table-correct n)

fib-fast : ∀ n → fst (table n) ≡ fib n
fib-fast n = cong fst (table-correct n)

------------------------------------------------------------------------
-- Binomial coefficients: Pascal's rule as a recurrence ...

choose : Nat → Nat → Nat
choose _       zero    = 1
choose zero    (suc k) = 0
choose (suc n) (suc k) = choose n k + choose n (suc k)

-- ... and as a table, one row at a time. Missing entries read as 0.
get : List Nat → Nat → Nat
get []       _       = 0
get (x ∷ xs) zero    = x
get (x ∷ xs) (suc k) = get xs k

-- Pointwise sum of two rows of possibly different lengths.
add : List Nat → List Nat → List Nat
add []       ys       = ys
add (x ∷ xs) []       = x ∷ xs
add (x ∷ xs) (y ∷ ys) = x + y ∷ add xs ys

+-identityʳ : ∀ n → n + 0 ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

get-add : ∀ xs ys k → get (add xs ys) k ≡ get xs k + get ys k
get-add []       ys       k       = refl
get-add (x ∷ xs) []       zero    = sym (+-identityʳ x)
get-add (x ∷ xs) []       (suc k) = sym (+-identityʳ (get xs k))
get-add (x ∷ xs) (y ∷ ys) zero    = refl
get-add (x ∷ xs) (y ∷ ys) (suc k) = get-add xs ys k

-- Each row is the previous one added to itself shifted by one place.
next : List Nat → List Nat
next r = add (0 ∷ r) r

row : Nat → List Nat
row zero    = 1 ∷ []
row (suc n) = next (row n)

-- The table agrees with the recurrence at every position, including the
-- zeros beyond the end of each row.
row-correct : ∀ n k → get (row n) k ≡ choose n k
row-correct zero    zero    = refl
row-correct zero    (suc k) = refl
row-correct (suc n) zero    = trans (get-add (0 ∷ row n) (row n) zero) (row-correct n zero)
row-correct (suc n) (suc k) =
  trans (get-add (0 ∷ row n) (row n) (suc k))
        (cong₂ _+_ (row-correct n k) (row-correct n (suc k)))

pascal : row 4 ≡ 1 ∷ 4 ∷ 6 ∷ 4 ∷ 1 ∷ []
pascal = refl
