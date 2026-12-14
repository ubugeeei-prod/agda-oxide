module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

infixr 2 _≡⟨_⟩_
infix  3 _∎

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ refl ⟩ q = q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

-- The semiring laws of ℕ that the proofs below need.
+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-suc : ∀ a b → a + suc b ≡ suc (a + b)
+-suc zero    b = refl
+-suc (suc a) b = cong suc (+-suc a b)

+-comm : ∀ a b → a + b ≡ b + a
+-comm zero    zero    = refl
+-comm zero    (suc b) = cong suc (+-comm zero b)
+-comm (suc a) b       = trans (cong suc (+-comm a b)) (sym (+-suc b a))

-- Swap the middle terms of a sum of four.
interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
interchange a b c d =
  (a + b) + (c + d)  ≡⟨ +-assoc a b (c + d) ⟩
  a + (b + (c + d))  ≡⟨ cong (a +_) (sym (+-assoc b c d)) ⟩
  a + ((b + c) + d)  ≡⟨ cong (λ t → a + (t + d)) (+-comm b c) ⟩
  a + ((c + b) + d)  ≡⟨ cong (a +_) (+-assoc c b d) ⟩
  a + (c + (b + d))  ≡⟨ sym (+-assoc a c (b + d)) ⟩
  (a + c) + (b + d)  ∎

*-distribˡ : ∀ a b c → a * (b + c) ≡ a * b + a * c
*-distribˡ zero    b c = refl
*-distribˡ (suc a) b c =
  (b + c) + a * (b + c)        ≡⟨ cong ((b + c) +_) (*-distribˡ a b c) ⟩
  (b + c) + (a * b + a * c)    ≡⟨ interchange b c (a * b) (a * c) ⟩
  (b + a * b) + (c + a * c)    ∎

*-zeroʳ : ∀ a → a * zero ≡ zero
*-zeroʳ zero    = refl
*-zeroʳ (suc a) = *-zeroʳ a

-- Vectors of a fixed dimension, and matrices as vectors of rows.
infixr 5 _∷_
data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

Matrix : Nat → Nat → Set
Matrix m n = Vec (Vec Nat n) m

map : ∀ {A B n} → (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

zeros : ∀ {n} → Vec Nat n
zeros {zero}  = []
zeros {suc n} = 0 ∷ zeros

infixl 6 _⊕_
infix  7 _·_

-- Componentwise sum.
_⊕_ : ∀ {n} → Vec Nat n → Vec Nat n → Vec Nat n
[]       ⊕ []       = []
(x ∷ xs) ⊕ (y ∷ ys) = (x + y) ∷ (xs ⊕ ys)

-- Dot product.
_·_ : ∀ {n} → Vec Nat n → Vec Nat n → Nat
[]       · []       = 0
(x ∷ xs) · (y ∷ ys) = x * y + xs · ys

-- Matrix–vector product: each row dotted with the vector.
_⊛_ : ∀ {m n} → Matrix m n → Vec Nat n → Vec Nat m
M ⊛ v = map (_· v) M

-- The dot product distributes over vector addition.
·-distrib : ∀ {n} (u v w : Vec Nat n) → u · (v ⊕ w) ≡ u · v + u · w
·-distrib []       []       []       = refl
·-distrib (x ∷ u) (y ∷ v) (z ∷ w) =
  x * (y + z) + u · (v ⊕ w)            ≡⟨ cong₂ _+_ (*-distribˡ x y z) (·-distrib u v w) ⟩
  (x * y + x * z) + (u · v + u · w)    ≡⟨ interchange (x * y) (x * z) (u · v) (u · w) ⟩
  (x * y + u · v) + (x * z + u · w)    ∎

·-zeroʳ : ∀ {n} (u : Vec Nat n) → u · zeros ≡ 0
·-zeroʳ []      = refl
·-zeroʳ (x ∷ u) = cong₂ _+_ (*-zeroʳ x) (·-zeroʳ u)

-- A matrix is a linear map: it preserves sums and sends zero to zero.
⊛-additive : ∀ {m n} (M : Matrix m n) (v w : Vec Nat n) → M ⊛ (v ⊕ w) ≡ M ⊛ v ⊕ M ⊛ w
⊛-additive []      v w = refl
⊛-additive (r ∷ M) v w = cong₂ _∷_ (·-distrib r v w) (⊛-additive M v w)

⊛-zero : ∀ {m n} (M : Matrix m n) → M ⊛ zeros ≡ zeros
⊛-zero []      = refl
⊛-zero (r ∷ M) = cong₂ _∷_ (·-zeroʳ r) (⊛-zero M)

-- A concrete instance computes by evaluation.
A : Matrix 2 3
A = (1 ∷ 2 ∷ 3 ∷ []) ∷ (0 ∷ 1 ∷ 4 ∷ []) ∷ []

applied : A ⊛ (1 ∷ 1 ∷ 2 ∷ []) ≡ 9 ∷ 9 ∷ []
applied = refl
