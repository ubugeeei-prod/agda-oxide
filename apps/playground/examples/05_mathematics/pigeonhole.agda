module pigeonhole where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The pigeonhole principle, proved for every n: any map from n + 1
-- pigeons to n holes sends two different pigeons to the same hole.
-- The proof is constructive, so the collision is found by computation,
-- as the last example shows. Corollaries: no injection Fin (suc n) →
-- Fin n, and among any n + 1 numbers below n two are equal.

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

infix 3 ¬_

_≢_ : ∀ {A : Set} → A → A → Set
x ≢ y = ¬ (x ≡ y)

infix 4 _≢_

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- The n holes.
data Fin : Nat → Set where
  zero : ∀ {n} → Fin (suc n)
  suc  : ∀ {n} → Fin n → Fin (suc n)

suc-injective : ∀ {n} {i j : Fin n} → suc i ≡ suc j → i ≡ j
suc-injective refl = refl

_≟_ : ∀ {n} (i j : Fin n) → (i ≡ j) ⊎ (i ≢ j)
zero  ≟ zero  = inj₁ refl
zero  ≟ suc j = inj₂ λ ()
suc i ≟ zero  = inj₂ λ ()
suc i ≟ suc j with i ≟ j
... | inj₁ p = inj₁ (cong suc p)
... | inj₂ p = inj₂ λ q → p (suc-injective q)

-- Two different pigeons in the same hole.
record Collision {m} {B : Set} (f : Fin m → B) : Set where
  constructor collision
  field
    i j      : Fin m
    distinct : i ≢ j
    same     : f i ≡ f j

-- Removing hole k from the holes: every other hole moves into Fin n,
-- injectively.
punch-out : ∀ {n} {k i : Fin (suc n)} → i ≢ k → Fin n
punch-out {n}     {zero}  {zero}  p = ⊥-elim (p refl)
punch-out {n}     {zero}  {suc i} p = i
punch-out {suc n} {suc k} {zero}  p = zero
punch-out {suc n} {suc k} {suc i} p = suc (punch-out λ q → p (cong suc q))

punch-out-injective : ∀ {n} {k i j : Fin (suc n)} (p : i ≢ k) (q : j ≢ k) →
                      punch-out p ≡ punch-out q → i ≡ j
punch-out-injective {n}     {zero}  {zero}  {j}     p q e = ⊥-elim (p refl)
punch-out-injective {n}     {zero}  {suc i} {zero}  p q e = ⊥-elim (q refl)
punch-out-injective {n}     {zero}  {suc i} {suc j} p q e = cong suc e
punch-out-injective {suc n} {suc k} {zero}  {zero}  p q e = refl
punch-out-injective {suc n} {suc k} {zero}  {suc j} p q ()
punch-out-injective {suc n} {suc k} {suc i} {zero}  p q ()
punch-out-injective {suc n} {suc k} {suc i} {suc j} p q e =
  cong suc (punch-out-injective (λ r → p (cong suc r)) (λ r → q (cong suc r))
                                (suc-injective e))

-- Either some pigeon of h sits in hole k, or none does.
search : ∀ {m n} (h : Fin m → Fin n) (k : Fin n) →
         Σ (Fin m) (λ i → h i ≡ k) ⊎ (∀ i → h i ≢ k)
search {zero}  h k = inj₂ λ ()
search {suc m} h k with h zero ≟ k
... | inj₁ p = inj₁ (zero , p)
... | inj₂ p with search (λ i → h (suc i)) k
...   | inj₁ (i , q) = inj₁ (suc i , q)
...   | inj₂ q       = inj₂ λ { zero → p ; (suc i) → q i }

-- The pigeonhole principle. Look at the hole k of the first pigeon. If
-- another pigeon shares it, that is the collision. Otherwise the other
-- n + 1 pigeons avoid k, so removing k maps them into n holes, and the
-- collision found there by induction is one of f, since removing a
-- hole is injective.
pigeonhole : ∀ n (f : Fin (suc n) → Fin n) → Collision f
pigeonhole zero    f with f zero
... | ()
pigeonhole (suc n) f with search (λ i → f (suc i)) (f zero)
... | inj₁ (i , p) = collision zero (suc i) (λ ()) (sym p)
... | inj₂ avoid with pigeonhole n (λ i → punch-out (avoid i))
...   | collision i j i≢j same =
          collision (suc i) (suc j) (λ q → i≢j (suc-injective q))
                    (punch-out-injective (avoid i) (avoid j) same)

-- No injection from n + 1 elements into n.
Injective : ∀ {m n} → (Fin m → Fin n) → Set
Injective f = ∀ {i j} → f i ≡ f j → i ≡ j

no-injection : ∀ n (f : Fin (suc n) → Fin n) → ¬ Injective f
no-injection n f inj with pigeonhole n f
... | collision i j i≢j same = i≢j (inj same)

-- The same principle for lists of numbers: a list of n + 1 numbers,
-- each below n, has a repeated value at two different positions.
data _<_ : Nat → Nat → Set where
  z<s : ∀ {n} → zero < suc n
  s<s : ∀ {m n} → m < n → suc m < suc n

infix 4 _<_

infixr 5 _∷_

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

lookup : ∀ {A n} → Vec A n → Fin n → A
lookup (x ∷ xs) zero    = x
lookup (x ∷ xs) (suc i) = lookup xs i

data All (P : Nat → Set) : ∀ {n} → Vec Nat n → Set where
  []  : All P []
  _∷_ : ∀ {n x} {xs : Vec Nat n} → P x → All P xs → All P (x ∷ xs)

all-lookup : ∀ {n P} {xs : Vec Nat n} → All P xs → ∀ i → P (lookup xs i)
all-lookup (p ∷ ps) zero    = p
all-lookup (p ∷ ps) (suc i) = all-lookup ps i

-- A number below n names a hole.
to-fin : ∀ {m n} → m < n → Fin n
to-fin z<s     = zero
to-fin (s<s p) = suc (to-fin p)

to-fin-injective : ∀ {m m' n} (p : m < n) (q : m' < n) → to-fin p ≡ to-fin q → m ≡ m'
to-fin-injective z<s     z<s     e = refl
to-fin-injective z<s     (s<s q) ()
to-fin-injective (s<s p) z<s     ()
to-fin-injective (s<s p) (s<s q) e = cong suc (to-fin-injective p q (suc-injective e))

repeated : ∀ n (xs : Vec Nat (suc n)) → All (λ x → x < n) xs →
           Collision (lookup xs)
repeated n xs bounded with pigeonhole n (λ i → to-fin (all-lookup bounded i))
... | collision i j i≢j same =
      collision i j i≢j (to-fin-injective (all-lookup bounded i) (all-lookup bounded j) same)

-- Five numbers below four: the proof finds that positions 1 and 3
-- both hold 2.
five : Vec Nat 5
five = 3 ∷ 2 ∷ 0 ∷ 2 ∷ 1 ∷ []

five-bounded : All (λ x → x < 4) five
five-bounded = s<s (s<s (s<s z<s)) ∷ s<s (s<s z<s) ∷ z<s ∷ s<s (s<s z<s) ∷ s<s z<s ∷ []

found : Collision.i (repeated 4 five five-bounded) ≡ suc zero
found = refl

found' : Collision.j (repeated 4 five five-bounded) ≡ suc (suc (suc zero))
found' = refl
