module Example where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Exclusive or is addition in the two-element field.
_xor_ : Bool → Bool → Bool
false xor b = b
true  xor false = true
true  xor true  = false

infixl 6 _xor_

cong₂ : ∀ {A B C : Set} (f : A → B → C) {a b c d} → a ≡ b → c ≡ d → f a c ≡ f b d
cong₂ f refl refl = refl

-- Rearranging a sum of four bits, checked on all sixteen cases.
interchange : ∀ a b c d → (a xor b) xor (c xor d) ≡ (a xor c) xor (b xor d)
interchange false false false false = refl
interchange false false false true  = refl
interchange false false true  false = refl
interchange false false true  true  = refl
interchange false true  false false = refl
interchange false true  false true  = refl
interchange false true  true  false = refl
interchange false true  true  true  = refl
interchange true  false false false = refl
interchange true  false false true  = refl
interchange true  false true  false = refl
interchange true  false true  true  = refl
interchange true  true  false false = refl
interchange true  true  false true  = refl
interchange true  true  true  false = refl
interchange true  true  true  true  = refl

-- A row of n cells. Cells beyond both ends are permanently dead.
data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

infixr 5 _∷_

-- An elementary rule maps (left, centre, right) to the next centre.
Rule : Set
Rule = Bool → Bool → Bool → Bool

-- `go rule l row` updates `row` whose left neighbour is `l`.
go : ∀ {n} → Rule → Bool → Vec Bool n → Vec Bool n
go rule l []                = []
go rule l (x ∷ [])          = rule l x false ∷ []
go rule l (x ∷ (y ∷ cells)) = rule l x y ∷ go rule x (y ∷ cells)

step : ∀ {n} → Rule → Vec Bool n → Vec Bool n
step rule = go rule false

-- Rule 90: each cell becomes the xor of its two neighbours.
rule90 : Rule
rule90 l _ r = l xor r

-- Wolfram's numbering: bit (4l + 2c + r) of the rule number.
half : Nat → Nat
half (suc (suc n)) = suc (half n)
half _             = zero

odd : Nat → Bool
odd zero          = false
odd (suc zero)    = true
odd (suc (suc n)) = odd n

bit : Nat → Nat → Bool
bit zero    n = odd n
bit (suc k) n = bit k (half n)

index : Bool → Bool → Bool → Nat
index false false false = 0
index false false true  = 1
index false true  false = 2
index false true  true  = 3
index true  false false = 4
index true  false true  = 5
index true  true  false = 6
index true  true  true  = 7

wolfram : Nat → Rule
wolfram n l c r = bit (index l c r) n

-- The rule number 90 decodes to the xor rule on all eight neighbourhoods.
decodes : ∀ l c r → wolfram 90 l c r ≡ rule90 l c r
decodes false false false = refl
decodes false false true  = refl
decodes false true  false = refl
decodes false true  true  = refl
decodes true  false false = refl
decodes true  false true  = refl
decodes true  true  false = refl
decodes true  true  true  = refl

-- Superposition of rows, cell by cell.
_⊕_ : ∀ {n} → Vec Bool n → Vec Bool n → Vec Bool n
[]       ⊕ []       = []
(x ∷ xs) ⊕ (y ∷ ys) = (x xor y) ∷ (xs ⊕ ys)

-- Rule 90 is linear: evolving a superposition superposes the evolutions.
go-linear : ∀ {n} l m (a b : Vec Bool n) →
  go rule90 (l xor m) (a ⊕ b) ≡ go rule90 l a ⊕ go rule90 m b
go-linear l m []                 []                 = refl
go-linear l m (x ∷ [])           (y ∷ [])           = cong₂ _∷_ (interchange l m false false) refl
go-linear l m (x ∷ (x′ ∷ xs))    (y ∷ (y′ ∷ ys))    =
  cong₂ _∷_ (interchange l m x′ y′) (go-linear x y (x′ ∷ xs) (y′ ∷ ys))

linear : ∀ {n} (a b : Vec Bool n) → step rule90 (a ⊕ b) ≡ step rule90 a ⊕ step rule90 b
linear = go-linear false false

-- A single live cell grows into Sierpiński's triangle.
o x : Bool
o = false
x = true

generation₀ : Vec Bool 7
generation₀ = o ∷ o ∷ o ∷ x ∷ o ∷ o ∷ o ∷ []

evolves : step rule90 (step rule90 (step rule90 generation₀))
        ≡ x ∷ o ∷ x ∷ o ∷ x ∷ o ∷ x ∷ []
evolves = refl

-- Rule 30 is not linear, and its first steps are irregular.
rule30 : step (wolfram 30) (step (wolfram 30) generation₀)
       ≡ o ∷ x ∷ x ∷ o ∷ o ∷ x ∷ o ∷ []
rule30 = refl
