module equality_and_induction where

-- Lesson 3: propositions as types, equality, and proofs by induction.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Step 1. A proposition is a type, and a proof is a value of that type.
-- `x ≡ y` has one constructor, `refl : x ≡ x`. So `refl` proves x ≡ y
-- exactly when x and y compute to the same value.

two-plus-two : 2 + 2 ≡ 4
two-plus-two = refl

-- `zero + n` computes to n, because _+_ is defined by recursion on its
-- first argument. So refl proves it for every n.
+-identityˡ : ∀ (n : Nat) → zero + n ≡ n
+-identityˡ n = refl

------------------------------------------------------------------------
-- Step 2. Equality is a congruence, symmetric and transitive. Matching on
-- `refl` tells Agda that both sides are the same, so the goal becomes
-- trivial.

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- Step 3. Induction is recursion in a proof. `n + zero` does not compute,
-- since n is unknown, so we look at the cases of n:
--
-- * zero + zero computes to zero;
-- * suc n + zero computes to suc (n + zero), and the recursive call
--   proves n + zero ≡ n; cong suc adds the suc to both sides.

+-identityʳ : ∀ (n : Nat) → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ (m n : Nat) → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-assoc : ∀ (a b c : Nat) → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

-- Commutativity combines the lemmas above with trans.
+-comm : ∀ (m n : Nat) → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

------------------------------------------------------------------------
-- Step 4. Chains of equations. These operators let a proof show each
-- intermediate expression. Lesson 6 explains how such mixfix operators
-- are declared.

infix  1 begin_
infixr 2 _≡⟨_⟩_
infix  3 _∎

begin_ : ∀ {A : Set} {x y : A} → x ≡ y → x ≡ y
begin p = p

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ p ⟩ q = trans p q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

*-distribʳ : ∀ (a b c : Nat) → (a + b) * c ≡ a * c + b * c
*-distribʳ zero    b c = refl
*-distribʳ (suc a) b c =
  begin
    c + (a + b) * c
  ≡⟨ cong (c +_) (*-distribʳ a b c) ⟩
    c + (a * c + b * c)
  ≡⟨ sym (+-assoc c (a * c) (b * c)) ⟩
    (c + a * c) + b * c
  ∎

------------------------------------------------------------------------
-- Step 5. Proofs about lists follow the same pattern.

infixr 5 _++_

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

reverse : ∀ {A : Set} → List A → List A
reverse []       = []
reverse (x ∷ xs) = reverse xs ++ (x ∷ [])

length-++ : ∀ {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

length-reverse : ∀ {A : Set} (xs : List A) → length (reverse xs) ≡ length xs
length-reverse []       = refl
length-reverse (x ∷ xs) =
  begin
    length (reverse xs ++ (x ∷ []))
  ≡⟨ length-++ (reverse xs) (x ∷ []) ⟩
    length (reverse xs) + 1
  ≡⟨ cong (_+ 1) (length-reverse xs) ⟩
    length xs + 1
  ≡⟨ +-comm (length xs) 1 ⟩
    suc (length xs)
  ∎

------------------------------------------------------------------------
-- Step 6. Falsehood and negation. The empty type has no constructors, so
-- it has no proofs. `¬ P` says that a proof of P would give one of ⊥.

data ⊥ : Set where

¬_ : Set → Set
¬ P = P → ⊥

-- In an absurd pattern `()`, Agda sees that no constructor fits: zero and
-- suc n are different constructors, so `zero ≡ suc n` has no proof.
zero≢suc : ∀ (n : Nat) → ¬ (zero ≡ suc n)
zero≢suc n ()

-- From ⊥ anything follows.
absurd : ∀ {A : Set} → ⊥ → A
absurd ()

-- suc is injective, and no number is its own successor.
suc-injective : ∀ {m n : Nat} → suc m ≡ suc n → m ≡ n
suc-injective refl = refl

n≢suc-n : ∀ (n : Nat) → ¬ (n ≡ suc n)
n≢suc-n zero    ()
n≢suc-n (suc n) p = n≢suc-n n (suc-injective p)
