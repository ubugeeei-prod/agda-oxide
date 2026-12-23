{-# OPTIONS --safe --without-K #-}

module termination_matrix where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)

-- How an argument relates to a parameter.
data Order : Set where
  less equal unknown : Order

-- A parameter is a bare variable or another pattern, which has to be compared.
data Parameter : Set where
  var : ℕ → Parameter
  other : Order → Parameter

data ⊥ : Set where

data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → ⊥) → Dec A

cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
cong-suc refl = refl

pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

cong-pred : ∀ {m n} → m ≡ n → pred m ≡ pred n
cong-pred refl = refl

_≟_ : ∀ (m n : ℕ) → Dec (m ≡ n)
zero ≟ zero = yes refl
zero ≟ suc n = no (λ ())
suc m ≟ zero = no (λ ())
suc m ≟ suc n with m ≟ n
... | yes same = yes (cong-suc same)
... | no differ = no (λ same → differ (cong-pred same))

-- The complete row compares a variable with every parameter.
relate : ℕ → Parameter → Order
relate x (var y) with x ≟ y
... | yes _ = equal
... | no _ = unknown
relate x (other order) = order

row : ℕ → List Parameter → List Order
row x [] = []
row x (p ∷ ps) = relate x p ∷ row x ps

-- The sparse row holds an entry only for the same variable and for the other
-- patterns. It skips the rest.
data Entry : Set where
  skip : Entry
  known : Order → Entry

sparse : ℕ → List Parameter → List Entry
sparse x [] = []
sparse x (var y ∷ ps) with x ≟ y
... | yes _ = known equal ∷ sparse x ps
... | no _ = skip ∷ sparse x ps
sparse x (other order ∷ ps) = known order ∷ sparse x ps

fill : List Entry → List Order
fill [] = []
fill (skip ∷ entries) = unknown ∷ fill entries
fill (known order ∷ entries) = order ∷ fill entries

-- Leaving out the parameters that are other variables loses nothing.
sparse-row : ∀ x ps → fill (sparse x ps) ≡ row x ps
sparse-row x [] = refl
sparse-row x (var y ∷ ps) with x ≟ y
... | yes _ rewrite sparse-row x ps = refl
... | no _ rewrite sparse-row x ps = refl
sparse-row x (other order ∷ ps) rewrite sparse-row x ps = refl
