module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- A monoid: an associative operation with a two-sided identity.
record Monoid (A : Set) : Set where
  field
    _∙_      : A → A → A
    ε        : A
    assoc    : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z)
    identityˡ : ∀ x → ε ∙ x ≡ x
    identityʳ : ∀ x → x ∙ ε ≡ x

open Monoid using (_∙_; ε; assoc; identityˡ; identityʳ)

-- In any monoid the identity is unique: another left identity equals ε.
identity-unique : ∀ {A} (M : Monoid A) (e : A) →
                  (∀ x → _∙_ M e x ≡ x) → e ≡ ε M
identity-unique M e left = trans (sym (identityʳ M e)) (left (ε M))

-- Three instances.
+-assoc : ∀ m n p → (m + n) + p ≡ m + (n + p)
+-assoc zero    n p = refl
+-assoc (suc m) n p = cong suc (+-assoc m n p)

+-identityʳ : ∀ n → n + zero ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

ℕ+ : Monoid Nat
ℕ+ = record { _∙_ = _+_ ; ε = 0 ; assoc = +-assoc
            ; identityˡ = λ _ → refl ; identityʳ = +-identityʳ }

_∧_ : Bool → Bool → Bool
true  ∧ b = b
false ∧ b = false

∧-assoc : ∀ a b c → (a ∧ b) ∧ c ≡ a ∧ (b ∧ c)
∧-assoc true  b c = refl
∧-assoc false b c = refl

∧-identityʳ : ∀ a → a ∧ true ≡ a
∧-identityʳ true  = refl
∧-identityʳ false = refl

All : Monoid Bool
All = record { _∙_ = _∧_ ; ε = true ; assoc = ∧-assoc
             ; identityˡ = λ _ → refl ; identityʳ = ∧-identityʳ }

infixr 5 _++_
_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

++-identityʳ : ∀ {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-identityʳ []       = refl
++-identityʳ (x ∷ xs) = cong (x ∷_) (++-identityʳ xs)

-- Lists form the free monoid on their elements.
Free : (A : Set) → Monoid (List A)
Free A = record { _∙_ = _++_ ; ε = [] ; assoc = ++-assoc
                ; identityˡ = λ _ → refl ; identityʳ = ++-identityʳ }

-- A homomorphism preserves the operation and the identity.
record Homomorphism {A B : Set} (M : Monoid A) (N : Monoid B) (f : A → B) : Set where
  field
    preserves-∙ : ∀ x y → f (_∙_ M x y) ≡ _∙_ N (f x) (f y)
    preserves-ε : f (ε M) ≡ ε N

-- Folding a list in a monoid is a homomorphism out of the free monoid.
fold : ∀ {A} → Monoid A → List A → A
fold M []       = ε M
fold M (x ∷ xs) = _∙_ M x (fold M xs)

fold-++ : ∀ {A} (M : Monoid A) (xs ys : List A) →
          fold M (xs ++ ys) ≡ _∙_ M (fold M xs) (fold M ys)
fold-++ M []       ys = sym (identityˡ M (fold M ys))
fold-++ M (x ∷ xs) ys =
  trans (cong (_∙_ M x) (fold-++ M xs ys)) (sym (assoc M x (fold M xs) (fold M ys)))

fold-hom : ∀ {A} (M : Monoid A) → Homomorphism (Free A) M (fold M)
fold-hom M = record { preserves-∙ = fold-++ M ; preserves-ε = refl }

-- Length is a homomorphism from lists to (ℕ, +, 0).
length : ∀ {A : Set} → List A → Nat
length []       = 0
length (x ∷ xs) = suc (length xs)

length-++ : ∀ {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

length-hom : ∀ {A} → Homomorphism (Free A) ℕ+ length
length-hom = record { preserves-∙ = length-++ ; preserves-ε = refl }

-- Folds compute: the conjunction of a list, and a sum.
all-true : fold All (true ∷ true ∷ false ∷ []) ≡ false
all-true = refl

sum : fold ℕ+ (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ 10
sum = refl
