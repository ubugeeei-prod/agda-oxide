module linear_algebra where

open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

------------------------------------------------------------------------
-- Equality and equational reasoning

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y : A} {u v : B} →
        x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

infixr 2 _≡⟨_⟩_
infix  3 _∎

_≡⟨_⟩_ : ∀ {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
x ≡⟨ p ⟩ q = trans p q

_∎ : ∀ {A : Set} (x : A) → x ≡ x
x ∎ = refl

------------------------------------------------------------------------
-- Scalars: a commutative semiring

record CommutativeSemiring (A : Set) : Set where
  infixl 6 _+_
  infixl 7 _*_
  field
    _+_ _*_   : A → A → A
    0# 1#     : A
    +-assoc   : ∀ x y z → (x + y) + z ≡ x + (y + z)
    +-comm    : ∀ x y → x + y ≡ y + x
    +-identity : ∀ x → 0# + x ≡ x
    *-assoc   : ∀ x y z → (x * y) * z ≡ x * (y * z)
    *-comm    : ∀ x y → x * y ≡ y * x
    *-identity : ∀ x → 1# * x ≡ x
    distrib   : ∀ x y z → x * (y + z) ≡ x * y + x * z
    zeroˡ     : ∀ x → 0# * x ≡ 0#

------------------------------------------------------------------------
-- Vectors and matrices

infixr 5 _∷_

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

map : ∀ {A B : Set} {n} → (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

map-∘ : ∀ {A B C : Set} {n} (f : B → C) (g : A → B) (xs : Vec A n) →
        map f (map g xs) ≡ map (λ x → f (g x)) xs
map-∘ f g []       = refl
map-∘ f g (x ∷ xs) = cong (f (g x) ∷_) (map-∘ f g xs)

map-cong : ∀ {A B : Set} {n} {f g : A → B} → (∀ x → f x ≡ g x) →
           (xs : Vec A n) → map f xs ≡ map g xs
map-cong eq []       = refl
map-cong eq (x ∷ xs) = cong₂ _∷_ (eq x) (map-cong eq xs)

-- An m × n matrix is m rows of length n.
Matrix : Set → Nat → Nat → Set
Matrix A m n = Vec (Vec A n) m

------------------------------------------------------------------------
-- Linear algebra over any commutative semiring

module Linear {A : Set} (R : CommutativeSemiring A) where
  open CommutativeSemiring R using (_+_; _*_; 0#; 1#; +-assoc; +-comm; +-identity;
                                    *-assoc; *-comm; *-identity; distrib; zeroˡ)

  +-identityʳ : ∀ x → x + 0# ≡ x
  +-identityʳ x = trans (+-comm x 0#) (+-identity x)

  zeroʳ : ∀ x → x * 0# ≡ 0#
  zeroʳ x = trans (*-comm x 0#) (zeroˡ x)

  distribʳ : ∀ x y z → (y + z) * x ≡ y * x + z * x
  distribʳ x y z = trans (*-comm (y + z) x)
    (trans (distrib x y z) (cong₂ _+_ (*-comm x y) (*-comm x z)))

  -- Swap the middle terms of a sum of four.
  interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  interchange a b c d =
    (a + b) + (c + d)  ≡⟨ +-assoc a b (c + d) ⟩
    a + (b + (c + d))  ≡⟨ cong (a +_) (sym (+-assoc b c d)) ⟩
    a + ((b + c) + d)  ≡⟨ cong (λ t → a + (t + d)) (+-comm b c) ⟩
    a + ((c + b) + d)  ≡⟨ cong (a +_) (+-assoc c b d) ⟩
    a + (c + (b + d))  ≡⟨ sym (+-assoc a c (b + d)) ⟩
    (a + c) + (b + d)  ∎

  ----------------------------------------------------------------------
  -- The vector space structure: Aⁿ is a module over A.

  infixl 6 _⊕_
  infixr 7 _·_

  0ᵛ : ∀ {n} → Vec A n
  0ᵛ {zero}  = []
  0ᵛ {suc n} = 0# ∷ 0ᵛ

  _⊕_ : ∀ {n} → Vec A n → Vec A n → Vec A n
  []       ⊕ []       = []
  (x ∷ xs) ⊕ (y ∷ ys) = (x + y) ∷ (xs ⊕ ys)

  _·_ : ∀ {n} → A → Vec A n → Vec A n
  a · v = map (a *_) v

  ⊕-assoc : ∀ {n} (u v w : Vec A n) → (u ⊕ v) ⊕ w ≡ u ⊕ (v ⊕ w)
  ⊕-assoc []       []       []       = refl
  ⊕-assoc (x ∷ xs) (y ∷ ys) (z ∷ zs) = cong₂ _∷_ (+-assoc x y z) (⊕-assoc xs ys zs)

  ⊕-comm : ∀ {n} (u v : Vec A n) → u ⊕ v ≡ v ⊕ u
  ⊕-comm []       []       = refl
  ⊕-comm (x ∷ xs) (y ∷ ys) = cong₂ _∷_ (+-comm x y) (⊕-comm xs ys)

  ⊕-identity : ∀ {n} (v : Vec A n) → 0ᵛ ⊕ v ≡ v
  ⊕-identity []       = refl
  ⊕-identity (x ∷ xs) = cong₂ _∷_ (+-identity x) (⊕-identity xs)

  ·-distrib-⊕ : ∀ {n} a (u v : Vec A n) → a · (u ⊕ v) ≡ a · u ⊕ a · v
  ·-distrib-⊕ a []       []       = refl
  ·-distrib-⊕ a (x ∷ xs) (y ∷ ys) = cong₂ _∷_ (distrib a x y) (·-distrib-⊕ a xs ys)

  +-distrib-· : ∀ {n} a b (v : Vec A n) → (a + b) · v ≡ a · v ⊕ b · v
  +-distrib-· a b []       = refl
  +-distrib-· a b (x ∷ xs) = cong₂ _∷_ (distribʳ x a b) (+-distrib-· a b xs)

  ·-assoc : ∀ {n} a b (v : Vec A n) → (a * b) · v ≡ a · (b · v)
  ·-assoc a b []       = refl
  ·-assoc a b (x ∷ xs) = cong₂ _∷_ (*-assoc a b x) (·-assoc a b xs)

  ·-identity : ∀ {n} (v : Vec A n) → 1# · v ≡ v
  ·-identity []       = refl
  ·-identity (x ∷ xs) = cong₂ _∷_ (*-identity x) (·-identity xs)

  ----------------------------------------------------------------------
  -- The dot product is a symmetric bilinear form.

  infix 8 _•_

  _•_ : ∀ {n} → Vec A n → Vec A n → A
  []       • []       = 0#
  (x ∷ xs) • (y ∷ ys) = x * y + xs • ys

  •-comm : ∀ {n} (u v : Vec A n) → u • v ≡ v • u
  •-comm []       []       = refl
  •-comm (x ∷ xs) (y ∷ ys) = cong₂ _+_ (*-comm x y) (•-comm xs ys)

  •-distribʳ : ∀ {n} (u v w : Vec A n) → (u ⊕ v) • w ≡ u • w + v • w
  •-distribʳ []       []       []       = sym (+-identity 0#)
  •-distribʳ (x ∷ xs) (y ∷ ys) (z ∷ zs) =
    (x + y) * z + (xs ⊕ ys) • zs              ≡⟨ cong₂ _+_ (distribʳ z x y) (•-distribʳ xs ys zs) ⟩
    (x * z + y * z) + (xs • zs + ys • zs)     ≡⟨ interchange (x * z) (y * z) (xs • zs) (ys • zs) ⟩
    (x * z + xs • zs) + (y * z + ys • zs)     ∎

  •-distribˡ : ∀ {n} (u v w : Vec A n) → u • (v ⊕ w) ≡ u • v + u • w
  •-distribˡ u v w =
    u • (v ⊕ w)        ≡⟨ •-comm u (v ⊕ w) ⟩
    (v ⊕ w) • u        ≡⟨ •-distribʳ v w u ⟩
    v • u + w • u      ≡⟨ cong₂ _+_ (•-comm v u) (•-comm w u) ⟩
    u • v + u • w      ∎

  •-scaleˡ : ∀ {n} a (u v : Vec A n) → (a · u) • v ≡ a * (u • v)
  •-scaleˡ a []       []       = sym (zeroʳ a)
  •-scaleˡ a (x ∷ xs) (y ∷ ys) =
    (a * x) * y + (a · xs) • ys    ≡⟨ cong₂ _+_ (*-assoc a x y) (•-scaleˡ a xs ys) ⟩
    a * (x * y) + a * (xs • ys)    ≡⟨ sym (distrib a (x * y) (xs • ys)) ⟩
    a * (x * y + xs • ys)          ∎

  •-scaleʳ : ∀ {n} a (u v : Vec A n) → u • (a · v) ≡ a * (u • v)
  •-scaleʳ a u v = trans (•-comm u (a · v)) (trans (•-scaleˡ a v u) (cong (a *_) (•-comm v u)))

  •-zeroˡ : ∀ {n} (v : Vec A n) → 0ᵛ • v ≡ 0#
  •-zeroˡ []       = refl
  •-zeroˡ (x ∷ xs) = trans (cong₂ _+_ (zeroˡ x) (•-zeroˡ xs)) (+-identity 0#)

  ----------------------------------------------------------------------
  -- Matrices act linearly on vectors.

  infixr 7 _⊛_

  _⊛_ : ∀ {m n} → Matrix A m n → Vec A n → Vec A m
  M ⊛ v = map (_• v) M

  ⊛-⊕ : ∀ {m n} (M : Matrix A m n) (u v : Vec A n) → M ⊛ (u ⊕ v) ≡ M ⊛ u ⊕ M ⊛ v
  ⊛-⊕ []      u v = refl
  ⊛-⊕ (r ∷ M) u v = cong₂ _∷_ (•-distribˡ r u v) (⊛-⊕ M u v)

  ⊛-· : ∀ {m n} (M : Matrix A m n) a (v : Vec A n) → M ⊛ (a · v) ≡ a · (M ⊛ v)
  ⊛-· []      a v = refl
  ⊛-· (r ∷ M) a v = cong₂ _∷_ (•-scaleʳ a r v) (⊛-· M a v)

  ⊛-0 : ∀ {m n} (M : Matrix A m n) → M ⊛ 0ᵛ ≡ 0ᵛ
  ⊛-0 []      = refl
  ⊛-0 (r ∷ M) = cong₂ _∷_ (trans (•-comm r 0ᵛ) (•-zeroˡ r)) (⊛-0 M)

  -- The identity matrix: ones on the diagonal, zeros elsewhere.
  I : ∀ {n} → Matrix A n n
  I {zero}  = []
  I {suc n} = (1# ∷ 0ᵛ) ∷ map (0# ∷_) I

  I-⊛ : ∀ {n} (v : Vec A n) → I ⊛ v ≡ v
  I-⊛ []       = refl
  I-⊛ (x ∷ xs) = cong₂ _∷_
    (1# * x + 0ᵛ • xs    ≡⟨ cong₂ _+_ (*-identity x) (•-zeroˡ xs) ⟩
     x + 0#              ≡⟨ +-identityʳ x ⟩
     x                   ∎)
    (map (_• (x ∷ xs)) (map (0# ∷_) I)   ≡⟨ map-∘ (_• (x ∷ xs)) (0# ∷_) I ⟩
     map (λ r → 0# * x + r • xs) I        ≡⟨ map-cong (λ r → cong (_+ r • xs) (zeroˡ x)) I ⟩
     map (λ r → 0# + r • xs) I            ≡⟨ map-cong (λ r → +-identity (r • xs)) I ⟩
     I ⊛ xs                               ≡⟨ I-⊛ xs ⟩
     xs                                   ∎)

------------------------------------------------------------------------
-- The naturals form a commutative semiring.

module ℕ-laws where
  +-assoc : ∀ m n p → (m +ℕ n) +ℕ p ≡ m +ℕ (n +ℕ p)
  +-assoc zero    n p = refl
  +-assoc (suc m) n p = cong suc (+-assoc m n p)

  +-identityʳ : ∀ n → n +ℕ zero ≡ n
  +-identityʳ zero    = refl
  +-identityʳ (suc n) = cong suc (+-identityʳ n)

  +-suc : ∀ m n → m +ℕ suc n ≡ suc (m +ℕ n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  +-comm : ∀ m n → m +ℕ n ≡ n +ℕ m
  +-comm zero    n = sym (+-identityʳ n)
  +-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

  *-distribʳ : ∀ x y z → (y +ℕ z) *ℕ x ≡ y *ℕ x +ℕ z *ℕ x
  *-distribʳ x zero    z = refl
  *-distribʳ x (suc y) z =
    trans (cong (x +ℕ_) (*-distribʳ x y z)) (sym (+-assoc x (y *ℕ x) (z *ℕ x)))

  *-zeroʳ : ∀ n → n *ℕ zero ≡ zero
  *-zeroʳ zero    = refl
  *-zeroʳ (suc n) = *-zeroʳ n

  *-suc : ∀ m n → m *ℕ suc n ≡ m +ℕ m *ℕ n
  *-suc zero    n = refl
  *-suc (suc m) n = cong suc
    (trans (cong (n +ℕ_) (*-suc m n))
      (trans (sym (+-assoc n m (m *ℕ n)))
        (trans (cong (_+ℕ m *ℕ n) (+-comm n m)) (+-assoc m n (m *ℕ n)))))

  *-comm : ∀ m n → m *ℕ n ≡ n *ℕ m
  *-comm zero    n = sym (*-zeroʳ n)
  *-comm (suc m) n = trans (cong (n +ℕ_) (*-comm m n)) (sym (*-suc n m))

  *-assoc : ∀ m n p → (m *ℕ n) *ℕ p ≡ m *ℕ (n *ℕ p)
  *-assoc zero    n p = refl
  *-assoc (suc m) n p = trans (*-distribʳ p n (m *ℕ n)) (cong (n *ℕ p +ℕ_) (*-assoc m n p))

ℕ-semiring : CommutativeSemiring Nat
ℕ-semiring = record
  { _+_ = _+ℕ_ ; _*_ = _*ℕ_ ; 0# = 0 ; 1# = 1
  ; +-assoc = ℕ-laws.+-assoc ; +-comm = ℕ-laws.+-comm ; +-identity = λ _ → refl
  ; *-assoc = ℕ-laws.*-assoc ; *-comm = ℕ-laws.*-comm ; *-identity = ℕ-laws.+-identityʳ
  ; distrib = λ x y z → trans (ℕ-laws.*-comm x (y +ℕ z))
      (trans (ℕ-laws.*-distribʳ x y z) (cong₂ _+ℕ_ (ℕ-laws.*-comm y x) (ℕ-laws.*-comm z x)))
  ; zeroˡ = λ _ → refl }

open Linear ℕ-semiring using (_⊛_; _•_; _⊕_; I; ⊛-⊕)

rotation : Matrix Nat 2 2
rotation = (0 ∷ 1 ∷ []) ∷ (1 ∷ 0 ∷ []) ∷ []

swaps : rotation ⊛ (3 ∷ 4 ∷ []) ≡ 4 ∷ 3 ∷ []
swaps = refl

dot-example : (1 ∷ 2 ∷ 3 ∷ []) • (4 ∷ 5 ∷ 6 ∷ []) ≡ 32
dot-example = refl

------------------------------------------------------------------------
-- The Booleans with "or" and "and" form a commutative semiring too:
-- matrices over it describe relations, and ⊛ computes images.

_∨_ _∧_ : Bool → Bool → Bool
true  ∨ b = true
false ∨ b = b
true  ∧ b = b
false ∧ b = false

Bool-semiring : CommutativeSemiring Bool
Bool-semiring = record
  { _+_ = _∨_ ; _*_ = _∧_ ; 0# = false ; 1# = true
  ; +-assoc = λ { true _ _ → refl ; false _ _ → refl }
  ; +-comm = λ { true true → refl ; true false → refl ; false true → refl ; false false → refl }
  ; +-identity = λ _ → refl
  ; *-assoc = λ { true _ _ → refl ; false _ _ → refl }
  ; *-comm = λ { true true → refl ; true false → refl ; false true → refl ; false false → refl }
  ; *-identity = λ _ → refl
  ; distrib = λ { true _ _ → refl ; false _ _ → refl }
  ; zeroˡ = λ _ → refl }

-- The successor relation on {0, 1, 2}, applied to the set {0}.
successor : Matrix Bool 3 3
successor = (false ∷ false ∷ false ∷ [])
          ∷ (true  ∷ false ∷ false ∷ [])
          ∷ (false ∷ true  ∷ false ∷ [])
          ∷ []

open Linear Bool-semiring using () renaming (_⊛_ to _⊛ᴮ_)

image : successor ⊛ᴮ (true ∷ false ∷ false ∷ []) ≡ false ∷ true ∷ false ∷ []
image = refl
