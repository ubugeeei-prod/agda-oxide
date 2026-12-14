module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

infixr 2 _≡⟨_⟩_
infix  3 _∎

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ refl ⟩ q = q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

infixr 5 _++_

-- A singly linked list is either empty or a cell holding a value and the rest.
_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : ∀ {A : Set} → List A → Nat
length []       = zero
length (x ∷ xs) = suc (length xs)

-- Naive reversal appends each head at the end: quadratic time.
reverse : ∀ {A : Set} → List A → List A
reverse []       = []
reverse (x ∷ xs) = reverse xs ++ (x ∷ [])

-- Reversal with an accumulator: linear time.
revOnto : ∀ {A : Set} → List A → List A → List A
revOnto []       acc = acc
revOnto (x ∷ xs) acc = revOnto xs (x ∷ acc)

fastReverse : ∀ {A : Set} → List A → List A
fastReverse xs = revOnto xs []

-- The empty list is a two-sided identity and append is associative.
++-identityʳ : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-identityʳ []       = refl
++-identityʳ (x ∷ xs) = cong (x ∷_) (++-identityʳ xs)

++-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

-- Length turns append into addition.
length-++ : ∀ {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

-- Reversal is an anti-homomorphism: it swaps the order of the pieces.
reverse-++ : ∀ {A : Set} (xs ys : List A) →
             reverse (xs ++ ys) ≡ reverse ys ++ reverse xs
reverse-++ []       ys = sym (++-identityʳ (reverse ys))
reverse-++ (x ∷ xs) ys =
  reverse (xs ++ ys) ++ (x ∷ [])          ≡⟨ cong (_++ (x ∷ [])) (reverse-++ xs ys) ⟩
  (reverse ys ++ reverse xs) ++ (x ∷ [])  ≡⟨ ++-assoc (reverse ys) (reverse xs) (x ∷ []) ⟩
  reverse ys ++ (reverse xs ++ (x ∷ []))  ∎

-- Reversing twice gives the original list back.
reverse-involutive : ∀ {A : Set} (xs : List A) → reverse (reverse xs) ≡ xs
reverse-involutive []       = refl
reverse-involutive (x ∷ xs) =
  reverse (reverse xs ++ (x ∷ []))        ≡⟨ reverse-++ (reverse xs) (x ∷ []) ⟩
  x ∷ reverse (reverse xs)                ≡⟨ cong (x ∷_) (reverse-involutive xs) ⟩
  x ∷ xs                                  ∎

-- Reversal keeps the length.
+-zero : ∀ n → n + zero ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

length-reverse : ∀ {A : Set} (xs : List A) → length (reverse xs) ≡ length xs
length-reverse []       = refl
length-reverse (x ∷ xs) =
  length (reverse xs ++ (x ∷ []))         ≡⟨ length-++ (reverse xs) (x ∷ []) ⟩
  length (reverse xs) + 1                 ≡⟨ cong (_+ 1) (length-reverse xs) ⟩
  length xs + 1                           ≡⟨ +-suc (length xs) zero ⟩
  suc (length xs + 0)                     ≡⟨ cong suc (+-zero (length xs)) ⟩
  suc (length xs)                         ∎

-- The accumulator holds the reversed prefix, so the fast version agrees.
revOnto-spec : ∀ {A : Set} (xs acc : List A) → revOnto xs acc ≡ reverse xs ++ acc
revOnto-spec []       acc = refl
revOnto-spec (x ∷ xs) acc =
  revOnto xs (x ∷ acc)                    ≡⟨ revOnto-spec xs (x ∷ acc) ⟩
  reverse xs ++ (x ∷ acc)                 ≡⟨ sym (++-assoc (reverse xs) (x ∷ []) acc) ⟩
  (reverse xs ++ (x ∷ [])) ++ acc         ∎

fastReverse-correct : ∀ {A : Set} (xs : List A) → fastReverse xs ≡ reverse xs
fastReverse-correct xs =
  revOnto xs []                           ≡⟨ revOnto-spec xs [] ⟩
  reverse xs ++ []                        ≡⟨ ++-identityʳ (reverse xs) ⟩
  reverse xs                              ∎

example : fastReverse (1 ∷ 2 ∷ 3 ∷ []) ≡ 3 ∷ 2 ∷ 1 ∷ []
example = refl
