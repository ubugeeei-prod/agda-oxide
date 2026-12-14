module matrices where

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
-- Vectors and matrices over any type

infixr 5 _∷_

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

-- An m × n matrix is m rows of length n.
Matrix : Set → Nat → Nat → Set
Matrix A m n = Vec (Vec A n) m

replicate : ∀ {A : Set} {n} → A → Vec A n
replicate {n = zero}  x = []
replicate {n = suc n} x = x ∷ replicate x

map : ∀ {A B : Set} {n} → (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

zipWith : ∀ {A B C : Set} {n} → (A → B → C) → Vec A n → Vec B n → Vec C n
zipWith f []       []       = []
zipWith f (x ∷ xs) (y ∷ ys) = f x y ∷ zipWith f xs ys

map-cong : ∀ {A B : Set} {n} {f g : A → B} → (∀ x → f x ≡ g x) →
           (xs : Vec A n) → map f xs ≡ map g xs
map-cong eq []       = refl
map-cong eq (x ∷ xs) = cong₂ _∷_ (eq x) (map-cong eq xs)

map-∘ : ∀ {A B C : Set} {n} (f : B → C) (g : A → B) (xs : Vec A n) →
        map f (map g xs) ≡ map (λ x → f (g x)) xs
map-∘ f g []       = refl
map-∘ f g (x ∷ xs) = cong (f (g x) ∷_) (map-∘ f g xs)

map-const : ∀ {A B : Set} {n} (b : B) (xs : Vec A n) → map (λ _ → b) xs ≡ replicate b
map-const b []       = refl
map-const b (x ∷ xs) = cong (b ∷_) (map-const b xs)

-- Mapping two functions and zipping fuses into one map.
zipWith-map : ∀ {A B C D : Set} {n} (h : B → C → D) (f : A → B) (g : A → C) (xs : Vec A n) →
              zipWith h (map f xs) (map g xs) ≡ map (λ x → h (f x) (g x)) xs
zipWith-map h f g []       = refl
zipWith-map h f g (x ∷ xs) = cong (h (f x) (g x) ∷_) (zipWith-map h f g xs)

------------------------------------------------------------------------
-- Transposition

transpose : ∀ {A : Set} {m n} → Matrix A m n → Matrix A n m
transpose []      = replicate []
transpose (r ∷ M) = zipWith _∷_ r (transpose M)

-- Adding a column on the left adds a row on top of the transpose.
transpose-column : ∀ {A : Set} {m n} (c : Vec A n) (M : Matrix A n m) →
                   transpose (zipWith _∷_ c M) ≡ c ∷ transpose M
transpose-column []      []      = refl
transpose-column (x ∷ c) (r ∷ M) = cong (zipWith _∷_ (x ∷ r)) (transpose-column c M)

transpose-empty : ∀ {A : Set} {n} → transpose (replicate {Vec A zero} {n} []) ≡ []
transpose-empty {n = zero}  = refl
transpose-empty {n = suc n} = cong (zipWith _∷_ []) transpose-empty

-- Transposition is an involution.
transpose-involutive : ∀ {A : Set} {m n} (M : Matrix A m n) → transpose (transpose M) ≡ M
transpose-involutive []      = transpose-empty
transpose-involutive (r ∷ M) =
  trans (transpose-column r (transpose M)) (cong (r ∷_) (transpose-involutive M))

-- The transpose of a table of values f r c, with a row for each r and a
-- column for each c, has a row for each c.
transpose-table : ∀ {A B C : Set} {m n} (f : A → B → C) (rs : Vec A m) (cs : Vec B n) →
                  transpose (map (λ r → map (f r) cs) rs) ≡ map (λ c → map (λ r → f r c) rs) cs
transpose-table f []       cs = sym (map-const [] cs)
transpose-table f (r ∷ rs) cs =
  trans (cong (zipWith _∷_ (map (f r) cs)) (transpose-table f rs cs))
        (zipWith-map _∷_ (f r) (λ c → map (λ r′ → f r′ c) rs) cs)

------------------------------------------------------------------------
-- Scalars: a semiring. Associativity and the identity and distributive
-- laws need nothing more; the transpose of a product also needs
-- commutative multiplication.

record Semiring (A : Set) : Set where
  infixl 6 _+_
  infixl 7 _*_
  field
    _+_ _*_     : A → A → A
    0# 1#       : A
    +-assoc     : ∀ x y z → (x + y) + z ≡ x + (y + z)
    +-comm      : ∀ x y → x + y ≡ y + x
    +-identity  : ∀ x → 0# + x ≡ x
    *-assoc     : ∀ x y z → (x * y) * z ≡ x * (y * z)
    *-identityˡ : ∀ x → 1# * x ≡ x
    *-identityʳ : ∀ x → x * 1# ≡ x
    distribˡ    : ∀ x y z → x * (y + z) ≡ x * y + x * z
    distribʳ    : ∀ x y z → (y + z) * x ≡ y * x + z * x
    zeroˡ       : ∀ x → 0# * x ≡ 0#
    zeroʳ       : ∀ x → x * 0# ≡ 0#

module Matrices {A : Set} (R : Semiring A) where
  open Semiring R using (_+_; _*_; 0#; 1#; +-assoc; +-comm; +-identity; *-assoc;
                         *-identityˡ; *-identityʳ; distribˡ; distribʳ; zeroˡ; zeroʳ)

  interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  interchange a b c d =
    trans (+-assoc a b (c + d))
      (trans (cong (a +_) (trans (sym (+-assoc b c d))
                (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
        (sym (+-assoc a c (b + d))))

  ----------------------------------------------------------------------
  -- Vector operations

  infixl 6 _⊕_
  infixr 7 _·_

  0ᵛ : ∀ {n} → Vec A n
  0ᵛ = replicate 0#

  _⊕_ : ∀ {n} → Vec A n → Vec A n → Vec A n
  _⊕_ = zipWith _+_

  _·_ : ∀ {n} → A → Vec A n → Vec A n
  a · v = map (a *_) v

  ⊕-identityˡ : ∀ {n} (v : Vec A n) → 0ᵛ ⊕ v ≡ v
  ⊕-identityˡ []       = refl
  ⊕-identityˡ (x ∷ xs) = cong₂ _∷_ (+-identity x) (⊕-identityˡ xs)

  ⊕-identityʳ : ∀ {n} (v : Vec A n) → v ⊕ 0ᵛ ≡ v
  ⊕-identityʳ []       = refl
  ⊕-identityʳ (x ∷ xs) = cong₂ _∷_ (trans (+-comm x 0#) (+-identity x)) (⊕-identityʳ xs)

  ⊕-interchange : ∀ {n} (a b c d : Vec A n) → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  ⊕-interchange []       []       []       []       = refl
  ⊕-interchange (a ∷ as) (b ∷ bs) (c ∷ cs) (d ∷ ds) =
    cong₂ _∷_ (interchange a b c d) (⊕-interchange as bs cs ds)

  ·-⊕ : ∀ {n} a (u v : Vec A n) → a · (u ⊕ v) ≡ a · u ⊕ a · v
  ·-⊕ a []       []       = refl
  ·-⊕ a (x ∷ xs) (y ∷ ys) = cong₂ _∷_ (distribˡ a x y) (·-⊕ a xs ys)

  +-· : ∀ {n} a b (v : Vec A n) → (a + b) · v ≡ a · v ⊕ b · v
  +-· a b []       = refl
  +-· a b (x ∷ xs) = cong₂ _∷_ (distribʳ x a b) (+-· a b xs)

  ·-· : ∀ {n} a b (v : Vec A n) → (a * b) · v ≡ a · (b · v)
  ·-· a b []       = refl
  ·-· a b (x ∷ xs) = cong₂ _∷_ (*-assoc a b x) (·-· a b xs)

  0-· : ∀ {n} (v : Vec A n) → 0# · v ≡ 0ᵛ
  0-· []       = refl
  0-· (x ∷ xs) = cong₂ _∷_ (zeroˡ x) (0-· xs)

  ·-0 : ∀ {n} a → a · 0ᵛ {n} ≡ 0ᵛ
  ·-0 {zero}  a = refl
  ·-0 {suc n} a = cong₂ _∷_ (zeroʳ a) (·-0 a)

  1-· : ∀ {n} (v : Vec A n) → 1# · v ≡ v
  1-· []       = refl
  1-· (x ∷ xs) = cong₂ _∷_ (*-identityˡ x) (1-· xs)

  ----------------------------------------------------------------------
  -- A row vector times a matrix is the combination of the matrix's rows
  -- weighted by the vector's entries: (x ∷ v) ⊙ (r ∷ N) = x · r ⊕ v ⊙ N.

  infixl 7 _⊙_ _⊗_
  infixl 6 _⊞_

  _⊙_ : ∀ {m n} → Vec A m → Matrix A m n → Vec A n
  []       ⊙ []      = 0ᵛ
  (x ∷ xs) ⊙ (r ∷ N) = x · r ⊕ xs ⊙ N

  -- Row i of the product is row i of M times N.
  _⊗_ : ∀ {l m n} → Matrix A l m → Matrix A m n → Matrix A l n
  M ⊗ N = map (_⊙ N) M

  _⊞_ : ∀ {m n} → Matrix A m n → Matrix A m n → Matrix A m n
  _⊞_ = zipWith _⊕_

  -- ⊙ is linear in the row vector.
  0-⊙ : ∀ {m n} (N : Matrix A m n) → 0ᵛ ⊙ N ≡ 0ᵛ
  0-⊙ []      = refl
  0-⊙ (r ∷ N) = trans (cong₂ _⊕_ (0-· r) (0-⊙ N)) (⊕-identityˡ 0ᵛ)

  ⊕-⊙ : ∀ {m n} (u v : Vec A m) (N : Matrix A m n) → (u ⊕ v) ⊙ N ≡ u ⊙ N ⊕ v ⊙ N
  ⊕-⊙ []       []       []      = sym (⊕-identityˡ 0ᵛ)
  ⊕-⊙ (x ∷ xs) (y ∷ ys) (r ∷ N) =
    (x + y) · r ⊕ (xs ⊕ ys) ⊙ N              ≡⟨ cong₂ _⊕_ (+-· x y r) (⊕-⊙ xs ys N) ⟩
    (x · r ⊕ y · r) ⊕ (xs ⊙ N ⊕ ys ⊙ N)      ≡⟨ ⊕-interchange (x · r) (y · r) (xs ⊙ N) (ys ⊙ N) ⟩
    (x · r ⊕ xs ⊙ N) ⊕ (y · r ⊕ ys ⊙ N)      ∎

  ·-⊙ : ∀ {m n} a (v : Vec A m) (N : Matrix A m n) → (a · v) ⊙ N ≡ a · (v ⊙ N)
  ·-⊙ a []       []      = sym (·-0 a)
  ·-⊙ a (x ∷ xs) (r ∷ N) =
    (a * x) · r ⊕ (a · xs) ⊙ N     ≡⟨ cong₂ _⊕_ (·-· a x r) (·-⊙ a xs N) ⟩
    a · (x · r) ⊕ a · (xs ⊙ N)     ≡⟨ sym (·-⊕ a (x · r) (xs ⊙ N)) ⟩
    a · (x · r ⊕ xs ⊙ N)           ∎

  -- ⊙ distributes over a sum of matrices.
  ⊙-⊞ : ∀ {m n} (v : Vec A m) (N P : Matrix A m n) → v ⊙ (N ⊞ P) ≡ v ⊙ N ⊕ v ⊙ P
  ⊙-⊞ []       []      []      = sym (⊕-identityˡ 0ᵛ)
  ⊙-⊞ (x ∷ xs) (r ∷ N) (s ∷ P) =
    x · (r ⊕ s) ⊕ xs ⊙ (N ⊞ P)               ≡⟨ cong₂ _⊕_ (·-⊕ x r s) (⊙-⊞ xs N P) ⟩
    (x · r ⊕ x · s) ⊕ (xs ⊙ N ⊕ xs ⊙ P)      ≡⟨ ⊕-interchange (x · r) (x · s) (xs ⊙ N) (xs ⊙ P) ⟩
    (x · r ⊕ xs ⊙ N) ⊕ (x · s ⊕ xs ⊙ P)      ∎

  ----------------------------------------------------------------------
  -- Associativity

  ⊙-⊗ : ∀ {m n p} (v : Vec A m) (N : Matrix A m n) (P : Matrix A n p) →
        (v ⊙ N) ⊙ P ≡ v ⊙ (N ⊗ P)
  ⊙-⊗ []       []      P = 0-⊙ P
  ⊙-⊗ (x ∷ xs) (r ∷ N) P =
    (x · r ⊕ xs ⊙ N) ⊙ P          ≡⟨ ⊕-⊙ (x · r) (xs ⊙ N) P ⟩
    (x · r) ⊙ P ⊕ (xs ⊙ N) ⊙ P    ≡⟨ cong₂ _⊕_ (·-⊙ x r P) (⊙-⊗ xs N P) ⟩
    x · (r ⊙ P) ⊕ xs ⊙ (N ⊗ P)    ∎

  ⊗-assoc : ∀ {k l m n} (M : Matrix A k l) (N : Matrix A l m) (P : Matrix A m n) →
            (M ⊗ N) ⊗ P ≡ M ⊗ (N ⊗ P)
  ⊗-assoc []      N P = refl
  ⊗-assoc (v ∷ M) N P = cong₂ _∷_ (⊙-⊗ v N P) (⊗-assoc M N P)

  ----------------------------------------------------------------------
  -- The identity matrix

  I : ∀ {n} → Matrix A n n
  I {zero}  = []
  I {suc n} = (1# ∷ 0ᵛ) ∷ map (0# ∷_) I

  ⊗-identityˡ : ∀ {m n} (N : Matrix A m n) → I ⊗ N ≡ N
  ⊗-identityˡ []      = refl
  ⊗-identityˡ (r ∷ N) = cong₂ _∷_
    (trans (cong₂ _⊕_ (1-· r) (0-⊙ N)) (⊕-identityʳ r))
    (map (_⊙ (r ∷ N)) (map (0# ∷_) I)       ≡⟨ map-∘ (_⊙ (r ∷ N)) (0# ∷_) I ⟩
     map (λ e → 0# · r ⊕ e ⊙ N) I           ≡⟨ map-cong (λ e → trans (cong (_⊕ e ⊙ N) (0-· r))
                                                                    (⊕-identityˡ (e ⊙ N))) I ⟩
     I ⊗ N                                  ≡⟨ ⊗-identityˡ N ⟩
     N                                      ∎)

  -- Multiplying by a matrix whose rows gained a leading zero shifts the
  -- product right by a zero.
  ⊙-shift : ∀ {m n} (v : Vec A m) (N : Matrix A m n) → v ⊙ map (0# ∷_) N ≡ 0# ∷ (v ⊙ N)
  ⊙-shift []       []      = refl
  ⊙-shift (x ∷ xs) (r ∷ N) =
    trans (cong (x · (0# ∷ r) ⊕_) (⊙-shift xs N))
          (cong₂ _∷_ (trans (cong (_+ 0#) (zeroʳ x)) (+-identity 0#)) refl)

  ⊙-identity : ∀ {n} (v : Vec A n) → v ⊙ I ≡ v
  ⊙-identity []       = refl
  ⊙-identity (x ∷ xs) =
    x · (1# ∷ 0ᵛ) ⊕ xs ⊙ map (0# ∷_) I     ≡⟨ cong (x · (1# ∷ 0ᵛ) ⊕_) (⊙-shift xs I) ⟩
    (x * 1# + 0#) ∷ (x · 0ᵛ ⊕ xs ⊙ I)      ≡⟨ cong₂ _∷_ (trans (+-comm (x * 1#) 0#)
                                                         (trans (+-identity (x * 1#)) (*-identityʳ x)))
                                                       (trans (cong₂ _⊕_ (·-0 x) (⊙-identity xs))
                                                              (⊕-identityˡ xs)) ⟩
    x ∷ xs                                  ∎

  ⊗-identityʳ : ∀ {m n} (M : Matrix A m n) → M ⊗ I ≡ M
  ⊗-identityʳ []      = refl
  ⊗-identityʳ (v ∷ M) = cong₂ _∷_ (⊙-identity v) (⊗-identityʳ M)

  ----------------------------------------------------------------------
  -- Distributivity

  ⊗-distribˡ : ∀ {l m n} (M : Matrix A l m) (N P : Matrix A m n) →
               M ⊗ (N ⊞ P) ≡ M ⊗ N ⊞ M ⊗ P
  ⊗-distribˡ []      N P = refl
  ⊗-distribˡ (v ∷ M) N P = cong₂ _∷_ (⊙-⊞ v N P) (⊗-distribˡ M N P)

  ⊗-distribʳ : ∀ {l m n} (M N : Matrix A l m) (P : Matrix A m n) →
               (M ⊞ N) ⊗ P ≡ M ⊗ P ⊞ N ⊗ P
  ⊗-distribʳ []      []      P = refl
  ⊗-distribʳ (u ∷ M) (v ∷ N) P = cong₂ _∷_ (⊕-⊙ u v P) (⊗-distribʳ M N P)

  ----------------------------------------------------------------------
  -- Entries are dot products, and the transpose reverses a product.

  infix 8 _•_

  _•_ : ∀ {n} → Vec A n → Vec A n → A
  []       • []       = 0#
  (x ∷ xs) • (y ∷ ys) = x * y + xs • ys

  -- Entry j of v ⊙ N is v dotted with column j of N.
  ⊙-columns : ∀ {m n} (v : Vec A m) (N : Matrix A m n) → v ⊙ N ≡ map (v •_) (transpose N)
  ⊙-columns []       []      =
    sym (trans (map-cong (λ { [] → refl }) (replicate [])) (map-const 0# (replicate [])))
  ⊙-columns (x ∷ xs) (r ∷ N) =
    trans (cong (x · r ⊕_) (⊙-columns xs N)) (step r (transpose N))
    where
      step : ∀ {n} (r : Vec A n) (cs : Matrix A n _) →
             x · r ⊕ map (xs •_) cs ≡ map ((x ∷ xs) •_) (zipWith _∷_ r cs)
      step []       []       = refl
      step (y ∷ ys) (c ∷ cs) = cong ((x * y + xs • c) ∷_) (step ys cs)

  module Commutative (*-comm : ∀ x y → x * y ≡ y * x) where

    •-comm : ∀ {n} (u v : Vec A n) → u • v ≡ v • u
    •-comm []       []       = refl
    •-comm (x ∷ xs) (y ∷ ys) = cong₂ _+_ (*-comm x y) (•-comm xs ys)

    ⊗-transpose : ∀ {l m n} (M : Matrix A l m) (N : Matrix A m n) →
                  transpose (M ⊗ N) ≡ transpose N ⊗ transpose M
    ⊗-transpose M N =
      transpose (map (_⊙ N) M)                             ≡⟨ cong transpose (map-cong (λ v → ⊙-columns v N) M) ⟩
      transpose (map (λ r → map (r •_) (transpose N)) M)   ≡⟨ transpose-table _•_ M (transpose N) ⟩
      map (λ c → map (_• c) M) (transpose N)                ≡⟨ map-cong (λ c → map-cong (λ r → •-comm r c) M) (transpose N) ⟩
      map (λ c → map (c •_) M) (transpose N)                ≡⟨ map-cong (λ c → cong (map (c •_)) (sym (transpose-involutive M))) (transpose N) ⟩
      map (λ c → map (c •_) (transpose (transpose M))) (transpose N)
                                                           ≡⟨ map-cong (λ c → sym (⊙-columns c (transpose M))) (transpose N) ⟩
      transpose N ⊗ transpose M                            ∎

------------------------------------------------------------------------
-- Instances

-- The Booleans with "or" and "and": matrices are relations and the
-- product composes them.
_∨_ _∧_ : Bool → Bool → Bool
true  ∨ b = true
false ∨ b = b
true  ∧ b = b
false ∧ b = false

Bool-semiring : Semiring Bool
Bool-semiring = record
  { _+_ = _∨_ ; _*_ = _∧_ ; 0# = false ; 1# = true
  ; +-assoc = λ { true _ _ → refl ; false _ _ → refl }
  ; +-comm = λ { true true → refl ; true false → refl ; false true → refl ; false false → refl }
  ; +-identity = λ _ → refl
  ; *-assoc = λ { true _ _ → refl ; false _ _ → refl }
  ; *-identityˡ = λ _ → refl
  ; *-identityʳ = λ { true → refl ; false → refl }
  ; distribˡ = λ { true _ _ → refl ; false _ _ → refl }
  ; distribʳ = λ { true true _ → refl ; true false _ → refl
                 ; false true true → refl ; false true false → refl
                 ; false false true → refl ; false false false → refl }
  ; zeroˡ = λ _ → refl
  ; zeroʳ = λ { true → refl ; false → refl } }

open Matrices Bool-semiring using (_⊗_; I)

-- The successor relation on {0, 1, 2} composed with itself is "plus two".
successor : Matrix Bool 3 3
successor = (false ∷ true  ∷ false ∷ [])
          ∷ (false ∷ false ∷ true  ∷ [])
          ∷ (false ∷ false ∷ false ∷ [])
          ∷ []

plus-two : successor ⊗ successor ≡ (false ∷ false ∷ true ∷ [])
                                 ∷ (false ∷ false ∷ false ∷ [])
                                 ∷ (false ∷ false ∷ false ∷ [])
                                 ∷ []
plus-two = refl

-- The naturals form a semiring.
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
    distribʳ : ∀ x y z → (y +ℕ z) *ℕ x ≡ y *ℕ x +ℕ z *ℕ x
    distribʳ x zero    z = refl
    distribʳ x (suc y) z = trans (cong (x +ℕ_) (distribʳ x y z)) (sym (+-assoc x (y *ℕ x) (z *ℕ x)))
    *-assoc : ∀ m n p → (m *ℕ n) *ℕ p ≡ m *ℕ (n *ℕ p)
    *-assoc zero    n p = refl
    *-assoc (suc m) n p = trans (distribʳ p n (m *ℕ n)) (cong (n *ℕ p +ℕ_) (*-assoc m n p))
    *-identityʳ : ∀ n → n *ℕ 1 ≡ n
    *-identityʳ zero    = refl
    *-identityʳ (suc n) = cong suc (*-identityʳ n)
    *-zeroʳ : ∀ n → n *ℕ zero ≡ zero
    *-zeroʳ zero    = refl
    *-zeroʳ (suc n) = *-zeroʳ n
    distribˡ : ∀ x y z → x *ℕ (y +ℕ z) ≡ x *ℕ y +ℕ x *ℕ z
    distribˡ zero    y z = refl
    distribˡ (suc x) y z =
      trans (cong ((y +ℕ z) +ℕ_) (distribˡ x y z))
        (trans (+-assoc y z (x *ℕ y +ℕ x *ℕ z))
          (trans (cong (y +ℕ_) (trans (sym (+-assoc z (x *ℕ y) (x *ℕ z)))
                   (trans (cong (_+ℕ x *ℕ z) (+-comm z (x *ℕ y))) (+-assoc (x *ℕ y) z (x *ℕ z)))))
            (sym (+-assoc y (x *ℕ y) (z +ℕ x *ℕ z)))))


ℕ-semiring : Semiring Nat
ℕ-semiring = record
  { _+_ = _+ℕ_ ; _*_ = _*ℕ_ ; 0# = 0 ; 1# = 1
  ; +-assoc = ℕ-laws.+-assoc ; +-comm = ℕ-laws.+-comm ; +-identity = λ _ → refl
  ; *-assoc = ℕ-laws.*-assoc ; *-identityˡ = ℕ-laws.+-identityʳ ; *-identityʳ = ℕ-laws.*-identityʳ
  ; distribˡ = ℕ-laws.distribˡ ; distribʳ = ℕ-laws.distribʳ
  ; zeroˡ = λ _ → refl ; zeroʳ = ℕ-laws.*-zeroʳ }

open Matrices ℕ-semiring using () renaming (_⊗_ to _⊗ℕ_)

-- A Fibonacci step matrix, raised to the fourth power.
fibonacci : Matrix Nat 2 2
fibonacci = (1 ∷ 1 ∷ []) ∷ (1 ∷ 0 ∷ []) ∷ []

fibonacci⁴ : (fibonacci ⊗ℕ fibonacci) ⊗ℕ (fibonacci ⊗ℕ fibonacci) ≡ (5 ∷ 3 ∷ []) ∷ (3 ∷ 2 ∷ []) ∷ []
fibonacci⁴ = refl
