module implicit_arguments_and_vectors where

-- Lesson 2: implicit arguments and dependent types.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Step 1. Polymorphism. A function can take a type as an argument.

identity : (A : Set) → A → A
identity A x = x

seven : Nat
seven = identity Nat 7

-- Passing the type every time is tedious, and Agda can usually infer it.
-- Curly braces make an argument implicit: callers leave it out.

id : {A : Set} → A → A
id x = x

eight : Nat
eight = id 8

-- An implicit argument can still be given explicitly, in braces, by
-- position or by name.
nine : Nat
nine = id {Nat} 9

ten : Nat
ten = id {A = Nat} 10

-- `∀ {A B}` is shorthand for `{A : _} {B : _}`: Agda infers their types.
const : ∀ {A B : Set} → A → B → A
const x _ = x

compose : ∀ {A B C : Set} → (B → C) → (A → B) → A → C
compose g f x = g (f x)

------------------------------------------------------------------------
-- Step 2. Dependent types: a type may mention a value. `Vec A n` is the
-- type of lists of exactly n elements of type A. A is a parameter, the
-- same in every constructor; the length is an index, and each constructor
-- says which length it builds.

infixr 5 _∷_

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

-- `[]` and `_∷_` are also the constructors of List. Agda picks the right
-- ones from the expected type.

three : Vec Nat 3
three = 1 ∷ 2 ∷ 3 ∷ []

------------------------------------------------------------------------
-- Step 3. Types that rule out errors. `head` needs no case for the empty
-- vector: the type says the length is a successor, and `[]` has length
-- zero, so Agda knows that case cannot occur.

head : ∀ {A n} → Vec A (suc n) → A
head (x ∷ _) = x

tail : ∀ {A n} → Vec A (suc n) → Vec A n
tail (_ ∷ xs) = xs

-- Zipping demands two vectors of the same length, so no element is lost.
-- `Σ A (λ _ → B)` is the type of pairs; lesson 7 explains Σ in full.
zip : ∀ {A B n} → Vec A n → Vec B n → Vec (Σ A (λ _ → B)) n
zip []       []       = []
zip (x ∷ xs) (y ∷ ys) = (x , y) ∷ zip xs ys

------------------------------------------------------------------------
-- Step 4. Lengths are computed by the types. Appending a vector of length
-- m to one of length n gives length m + n, and Agda checks that the
-- definition agrees: in the second clause the expected length is
-- suc m + n, which computes to suc (m + n).

_++_ : ∀ {A m n} → Vec A m → Vec A n → Vec A (m + n)
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

replicate : ∀ {A} (n : Nat) → A → Vec A n
replicate zero    x = []
replicate (suc n) x = x ∷ replicate n x

map : ∀ {A B n} → (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

-- A matrix with m rows and n columns, and its transpose. The types alone
-- guarantee that every row of the result has length m.
Matrix : Set → Nat → Nat → Set
Matrix A m n = Vec (Vec A n) m

zipWith : ∀ {A B C n} → (A → B → C) → Vec A n → Vec B n → Vec C n
zipWith f []       []       = []
zipWith f (x ∷ xs) (y ∷ ys) = f x y ∷ zipWith f xs ys

transpose : ∀ {A m n} → Matrix A m n → Matrix A n m
transpose {n = n} []         = replicate n []
transpose         (row ∷ rs) = zipWith _∷_ row (transpose rs)

------------------------------------------------------------------------
-- Step 5. Indices that are not lengths. `Fin n` has exactly n elements,
-- the numbers below n, so a `Fin n` is a safe position in a `Vec A n`.

data Fin : Nat → Set where
  fzero : ∀ {n} → Fin (suc n)
  fsuc  : ∀ {n} → Fin n → Fin (suc n)

lookup : ∀ {A n} → Vec A n → Fin n → A
lookup (x ∷ _)  fzero    = x
lookup (_ ∷ xs) (fsuc i) = lookup xs i

-- `lookup three (fsuc (fsuc (fsuc fzero)))` would be a type error: there
-- is no fourth position in a vector of three.

------------------------------------------------------------------------
-- Step 6. Forgetting and recovering the index. A list has no length in
-- its type; converting it produces a vector whose length is computed from
-- the list.

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

fromList : ∀ {A} (xs : List A) → Vec A (length xs)
fromList []       = []
fromList (x ∷ xs) = x ∷ fromList xs

toList : ∀ {A n} → Vec A n → List A
toList []       = []
toList (x ∷ xs) = x ∷ toList xs

------------------------------------------------------------------------
-- Tests, checked by computation.

test-head : head three ≡ 1
test-head = refl

test-append : three ++ three ≡ 1 ∷ 2 ∷ 3 ∷ 1 ∷ 2 ∷ 3 ∷ []
test-append = refl

test-transpose : transpose ((1 ∷ 2 ∷ []) ∷ (3 ∷ 4 ∷ []) ∷ (5 ∷ 6 ∷ []) ∷ [])
               ≡ (1 ∷ 3 ∷ 5 ∷ []) ∷ (2 ∷ 4 ∷ 6 ∷ []) ∷ []
test-transpose = refl

test-lookup : lookup three (fsuc (fsuc fzero)) ≡ 3
test-lookup = refl

test-round-trip : toList (fromList (4 ∷ 5 ∷ [])) ≡ 4 ∷ 5 ∷ []
test-round-trip = refl

test-zip : zip three (map (λ n → n * n) three) ≡ (1 , 1) ∷ (2 , 4) ∷ (3 , 9) ∷ []
test-zip = refl
