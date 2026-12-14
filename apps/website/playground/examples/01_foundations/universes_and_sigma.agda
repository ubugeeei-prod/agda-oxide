module universes_and_sigma where

-- Lesson 7: universes, levels, and dependent pairs.

open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Step 1. Types have types. `Nat : Set`, and `Set : Set₁`, and
-- `Set₁ : Set₂`, and so on. If `Set : Set` held, a version of Russell's
-- paradox would make every type inhabited, so each universe lives in the
-- next one up.

-- A function that returns a type has a type in Set₁.
Pair : Set → Set → Set
Pair A B = Σ A (λ _ → B)

-- A list of types is a value of type List Set, which lives in Set₁.
Types : List Set
Types = Nat ∷ Bool ∷ []

-- A record with a type among its fields lives one universe up.
record Pointed : Set₁ where
  constructor pointed
  field
    Carrier : Set
    point   : Carrier

------------------------------------------------------------------------
-- Step 2. Universe polymorphism. A `Level` names a universe: `Set ℓ` with
-- ℓ = lzero is Set, with lsuc lzero is Set₁. Definitions can be generic in
-- the level, so one identity function serves every universe.

id : ∀ {ℓ} {A : Set ℓ} → A → A
id x = x

id-on-types : Set
id-on-types = id Nat      -- here A is Set, in Set₁

-- `_⊔_` is the larger of two levels: a pair of an A : Set a and a
-- B : Set b lives in Set (a ⊔ b).
record _×_ {a b : Level} (A : Set a) (B : Set b) : Set (a ⊔ b) where
  constructor _,,_
  field
    first  : A
    second : B

typed : Set × Nat
typed = Bool ,, 3

-- A predicate on A is a function into some universe; it lives one higher.
Pred : ∀ {ℓ} → Set ℓ → Set (lsuc ℓ)
Pred {ℓ} A = A → Set ℓ

------------------------------------------------------------------------
-- Step 3. Dependent functions. In `(n : Nat) → Vec n`, the result type
-- depends on the argument. A type family computed by recursion gives each
-- argument its own type: `Tuple A n` is A × … × A with n factors.

data ⊤ : Set where
  tt : ⊤

Tuple : Set → Nat → Set
Tuple A zero    = ⊤
Tuple A (suc n) = Σ A (λ _ → Tuple A n)

zeros : (n : Nat) → Tuple Nat n
zeros zero    = tt
zeros (suc n) = 0 , zeros n

-- The type of an n-ary function, computed from n.
Arrows : Nat → Set
Arrows zero    = Nat
Arrows (suc n) = Nat → Arrows n

sumN : (n : Nat) → Nat → Arrows n
sumN zero    acc = acc
sumN (suc n) acc = λ x → sumN n (acc + x)

test-sumN : sumN 3 0 1 2 3 ≡ 6
test-sumN = refl

------------------------------------------------------------------------
-- Step 4. Dependent pairs. `Σ A B` holds an `a : A` and a `B a`: the type
-- of the second component depends on the first. `fst` and `snd` project.

data Even : Nat → Set where
  even-zero : Even zero
  even-ss   : ∀ {n} → Even n → Even (suc (suc n))

-- "Some number is even": a witness, 4, and the proof that it is even.
an-even : Σ Nat Even
an-even = 4 , even-ss (even-ss even-zero)

-- Σ expresses existence: ∃ n. n + n ≡ 10.
∃ : ∀ {A : Set} → (A → Set) → Set
∃ {A} P = Σ A P

half-of-ten : ∃ (λ n → n + n ≡ 10)
half-of-ten = 5 , refl

-- Every number is double something, or double something plus one. The
-- proof computes the witness: a function returning a Σ is a program that
-- returns the answer together with its certificate.

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

parity : (n : Nat) → ∃ (λ k → k + k ≡ n) ⊎ ∃ (λ k → suc (k + k) ≡ n)
parity zero = inj₁ (0 , refl)
parity (suc n) with parity n
... | inj₁ (k , p) = inj₂ (k , cong suc p)
... | inj₂ (k , p) = inj₁ (suc k , trans (cong suc (+-suc k k)) (cong suc p))

half : Nat → Nat
half n with parity n
... | inj₁ (k , _) = k
... | inj₂ (k , _) = k

test-half : half 9 ≡ 4
test-half = refl

------------------------------------------------------------------------
-- Step 5. Σ over types: a value packed with its type. A list of such
-- packages can hold values of different types.

Dynamic : Set₁
Dynamic = Σ Set (λ A → A)

mixed : List Dynamic
mixed = (Nat , 3) ∷ (Bool , true) ∷ (Tuple Nat 2 , (1 , 2 , tt)) ∷ []

-- Choosing the type by a Bool: the second component's type depends on the
-- first component's value.
Choice : Bool → Set
Choice true  = Nat
Choice false = Bool

choices : List (Σ Bool Choice)
choices = (true , 42) ∷ (false , false) ∷ []

-- `A ∋ x` states the type of x where Agda could not infer it.
infix 0 _∋_

_∋_ : (A : Set) → A → A
A ∋ x = x

test-choice : snd (Σ Bool Choice ∋ (true , 42)) ≡ 42
test-choice = refl
