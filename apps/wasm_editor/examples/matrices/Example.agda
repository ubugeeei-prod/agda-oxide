module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

infixr 5 _∷_
data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

-- An m × n matrix is m rows of length n.
Matrix : Set → Nat → Nat → Set
Matrix A m n = Vec (Vec A n) m

replicate : ∀ {A n} → A → Vec A n
replicate {n = zero}  x = []
replicate {n = suc n} x = x ∷ replicate x

map : ∀ {A B n} → (A → B) → Vec A n → Vec B n
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

zipWith : ∀ {A B C n} → (A → B → C) → Vec A n → Vec B n → Vec C n
zipWith f []       []       = []
zipWith f (x ∷ xs) (y ∷ ys) = f x y ∷ zipWith f xs ys

-- Rows become columns.
transpose : ∀ {A m n} → Matrix A m n → Matrix A n m
transpose []         = replicate []
transpose (r ∷ rows) = zipWith _∷_ r (transpose rows)

-- Adding a column on the left adds a row on top of the transpose.
transpose-column : ∀ {A m n} (c : Vec A n) (M : Matrix A n m) →
                   transpose (zipWith _∷_ c M) ≡ c ∷ transpose M
transpose-column []      []      = refl
transpose-column (x ∷ c) (r ∷ M) = cong (zipWith _∷_ (x ∷ r)) (transpose-column c M)

-- Transposition is an involution, for matrices over any type.
transpose-involutive : ∀ {A m n} (M : Matrix A m n) → transpose (transpose M) ≡ M
transpose-involutive []      = transpose-empty
  where
  transpose-empty : ∀ {A n} → transpose (replicate {Vec A zero} {n} []) ≡ []
  transpose-empty {n = zero}  = refl
  transpose-empty {n = suc n} = cong (zipWith _∷_ []) transpose-empty
transpose-involutive (r ∷ M) =
  trans (transpose-column r (transpose M)) (cong (r ∷_) (transpose-involutive M))

-- The operations and laws of a semiring used by matrix multiplication.
record Semiring (A : Set) : Set where
  field
    0# 1#      : A
    _⊕_ _⊗_    : A → A → A
    ⊕-identityʳ : ∀ x → x ⊕ 0# ≡ x
    ⊗-identityʳ : ∀ x → x ⊗ 1# ≡ x
    ⊗-zeroʳ    : ∀ x → x ⊗ 0# ≡ 0#
    ⊕-identityˡ : ∀ x → 0# ⊕ x ≡ x

module Matrices {A : Set} (R : Semiring A) where
  open Semiring R using (0#; 1#; _⊕_; _⊗_; ⊕-identityʳ; ⊗-identityʳ; ⊗-zeroʳ; ⊕-identityˡ)

  dot : ∀ {n} → Vec A n → Vec A n → A
  dot []       []       = 0#
  dot (x ∷ xs) (y ∷ ys) = (x ⊗ y) ⊕ dot xs ys

  -- Entry (i, k) of the product is row i of M dotted with column k of N.
  _×_ : ∀ {m n p} → Matrix A m n → Matrix A n p → Matrix A m p
  M × N = map (λ row → map (dot row) (transpose N)) M

  identity : ∀ {n} → Matrix A n n
  identity {zero}  = []
  identity {suc n} = (1# ∷ replicate 0#) ∷ map (0# ∷_) identity

  dot-zeros : ∀ {n} (r : Vec A n) → dot r (replicate 0#) ≡ 0#
  dot-zeros []      = refl
  dot-zeros (x ∷ r) = trans (cong₂ _⊕_ (⊗-zeroʳ x) (dot-zeros r)) (⊕-identityˡ 0#)

  -- A row against the identity's columns: each picks out one entry.
  identity-row : ∀ {n} (r : Vec A n) → map (dot r) identity ≡ r
  identity-row []      = refl
  identity-row (x ∷ r) =
    cong₂ _∷_ (trans (cong₂ _⊕_ (⊗-identityʳ x) (dot-zeros r)) (⊕-identityʳ x))
              (trans (shifted identity) (identity-row r))
    where
    shifted : ∀ {k} (E : Matrix A k _) → map (dot (x ∷ r)) (map (0# ∷_) E) ≡ map (dot r) E
    shifted []      = refl
    shifted (e ∷ E) = cong₂ _∷_ (trans (cong (_⊕ dot r e) (⊗-zeroʳ x)) (⊕-identityˡ (dot r e)))
                                (shifted E)

  -- The identity matrix is symmetric.
  transpose-shift : ∀ {m n} (M : Matrix A m n) →
                    transpose (map (0# ∷_) M) ≡ replicate 0# ∷ transpose M
  transpose-shift []      = refl
  transpose-shift (r ∷ M) = cong (zipWith _∷_ (0# ∷ r)) (transpose-shift M)

  zip-replicate : ∀ {m n} (a : A) (M : Matrix A m n) → zipWith _∷_ (replicate a) M ≡ map (a ∷_) M
  zip-replicate a []      = refl
  zip-replicate a (r ∷ M) = cong ((a ∷ r) ∷_) (zip-replicate a M)

  transpose-identity : ∀ {n} → transpose (identity {n}) ≡ identity
  transpose-identity {zero}  = refl
  transpose-identity {suc n} =
    trans (cong (zipWith _∷_ (1# ∷ replicate 0#)) (transpose-shift identity))
          (cong ((1# ∷ replicate 0#) ∷_)
                (trans (cong (zipWith _∷_ (replicate 0#)) transpose-identity)
                       (zip-replicate 0# identity)))

  -- The identity matrix is a right unit of multiplication.
  ×-identityʳ : ∀ {m n} (M : Matrix A m n) → M × identity ≡ M
  ×-identityʳ []      = refl
  ×-identityʳ (r ∷ M) =
    cong₂ _∷_ (trans (cong (map (dot r)) transpose-identity) (identity-row r)) (×-identityʳ M)

-- The Booleans with "or" and "and" form a semiring.
_∨_ _∧_ : Bool → Bool → Bool
true  ∨ b = true
false ∨ b = b
true  ∧ b = b
false ∧ b = false

𝔹-semiring : Semiring Bool
𝔹-semiring = record
  { 0# = false ; 1# = true ; _⊕_ = _∨_ ; _⊗_ = _∧_
  ; ⊕-identityʳ = λ { true → refl ; false → refl }
  ; ⊗-identityʳ = λ { true → refl ; false → refl }
  ; ⊗-zeroʳ = λ { true → refl ; false → refl }
  ; ⊕-identityˡ = λ _ → refl }

-- Over the Booleans, the square of an adjacency matrix records the
-- two-step paths: here 1 → 2 → 3 is the only one.
open Matrices 𝔹-semiring using (_×_)

edges : Matrix Bool 3 3
edges = (false ∷ true ∷ false ∷ []) ∷ (false ∷ false ∷ true ∷ []) ∷ replicate false ∷ []

two-steps : edges × edges ≡ (false ∷ false ∷ true ∷ []) ∷ replicate false ∷ replicate false ∷ []
two-steps = refl
