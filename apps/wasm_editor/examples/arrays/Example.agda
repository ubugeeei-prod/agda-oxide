module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Fin n has exactly n elements: the valid indices of an array of size n.
data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)

-- An array of n elements is a length-indexed vector.
data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

infixr 5 _∷_

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

⊥-elim : ∀ {B : Set} → ⊥ → B
⊥-elim ()

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- Reading is total: an index can never be out of bounds.
_[_] : ∀ {A n} → Vec A n → Fin n → A
(x ∷ xs) [ zero  ] = x
(x ∷ xs) [ suc i ] = xs [ i ]

-- Writing replaces one element and keeps the length.
_[_]≔_ : ∀ {A n} → Vec A n → Fin n → A → Vec A n
(x ∷ xs) [ zero  ]≔ y = y ∷ xs
(x ∷ xs) [ suc i ]≔ y = x ∷ (xs [ i ]≔ y)

-- An array filled with one value, and an array built from its indices.
replicate : ∀ {A} n → A → Vec A n
replicate zero    x = []
replicate (suc n) x = x ∷ replicate n x

tabulate : ∀ {A} n → (Fin n → A) → Vec A n
tabulate zero    f = []
tabulate (suc n) f = f zero ∷ tabulate n (λ i → f (suc i))

-- Get after set: reading the written index returns the new value.
get-set : ∀ {A n} (xs : Vec A n) (i : Fin n) (y : A) → (xs [ i ]≔ y) [ i ] ≡ y
get-set (x ∷ xs) zero    y = refl
get-set (x ∷ xs) (suc i) y = get-set xs i y

-- Get after another set: other indices are untouched.
suc-injective : ∀ {n} {i j : Fin n} → ¬ (suc i ≡ suc j) → ¬ (i ≡ j)
suc-injective ne eq = ne (cong suc eq)

get-set-other : ∀ {A n} (xs : Vec A n) (i j : Fin n) (y : A) →
                ¬ (i ≡ j) → (xs [ i ]≔ y) [ j ] ≡ xs [ j ]
get-set-other (x ∷ xs) zero    zero    y ne = ⊥-elim (ne refl)
get-set-other (x ∷ xs) zero    (suc j) y ne = refl
get-set-other (x ∷ xs) (suc i) zero    y ne = refl
get-set-other (x ∷ xs) (suc i) (suc j) y ne =
  get-set-other xs i j y (suc-injective ne)

-- Set after set: the second write wins.
set-set : ∀ {A n} (xs : Vec A n) (i : Fin n) (y z : A) →
          ((xs [ i ]≔ y) [ i ]≔ z) ≡ (xs [ i ]≔ z)
set-set (x ∷ xs) zero    y z = refl
set-set (x ∷ xs) (suc i) y z = cong (x ∷_) (set-set xs i y z)

-- Set what is already there: nothing changes.
set-get : ∀ {A n} (xs : Vec A n) (i : Fin n) → (xs [ i ]≔ (xs [ i ])) ≡ xs
set-get (x ∷ xs) zero    = refl
set-get (x ∷ xs) (suc i) = cong (x ∷_) (set-get xs i)

-- Reading a replicated or tabulated array.
get-replicate : ∀ {A n} (x : A) (i : Fin n) → replicate n x [ i ] ≡ x
get-replicate x zero    = refl
get-replicate x (suc i) = get-replicate x i

get-tabulate : ∀ {A n} (f : Fin n → A) (i : Fin n) → tabulate n f [ i ] ≡ f i
get-tabulate f zero    = refl
get-tabulate f (suc i) = get-tabulate (λ j → f (suc j)) i

-- A concrete array and a few reads and writes.
primes : Vec Nat 4
primes = 2 ∷ 3 ∷ 5 ∷ 7 ∷ []

third : primes [ suc (suc zero) ] ≡ 5
third = refl

patched : (primes [ zero ]≔ 11) ≡ 11 ∷ 3 ∷ 5 ∷ 7 ∷ []
patched = refl
