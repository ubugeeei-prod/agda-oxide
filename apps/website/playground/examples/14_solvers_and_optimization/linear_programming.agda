module linear_programming where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_; div-helper; mod-helper)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Linear programming with certificates. The primal problem is
--
--   maximise c · x  subject to  A x ≤ b  and  x ≥ 0,
--
-- and its dual is to minimise b · y subject to Aᵀ y ≥ c and y ≥ 0. All
-- numbers are non-negative rationals, written as natural vectors over a
-- positive common denominator: x = q / e and y = p / d.
--
-- Proved: weak duality, d (c · q) ≤ e (b · p) for every feasible pair, and
-- its consequence that a feasible pair with equal objectives is optimal
-- on both sides. A checker decides feasibility and the equality, so an
-- accepted certificate is a proof of optimality.
--
-- Computed, not proved: a simplex method over signed fractions, with
-- Bland's rule and fuel, which solves the problem and reads the primal
-- solution and the dual prices off its final tableau. Its output is only
-- trusted once the checker accepts it.

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

infix 4 _≤_ _≤ᵥ_ _≤?_ _≤ᵥ?_ _≟_
infixr 7 _⋆_
infixl 7 _·_ _ᵀ·_
infixl 6 _⊕_
infix 3 ¬_
infixr 5 _∷_

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- The semiring of the naturals

+-identityʳ : ∀ n → n + 0 ≡ n
+-identityʳ zero    = refl
+-identityʳ (suc n) = cong suc (+-identityʳ n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-identityʳ n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

-- (a + b) + (c + d) ≡ (a + c) + (b + d)
interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
interchange a b c d =
  trans (+-assoc a b (c + d))
  (trans (cong (a +_) (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
         (sym (+-assoc a c (b + d))))

*-zeroʳ : ∀ n → n * 0 ≡ 0
*-zeroʳ zero    = refl
*-zeroʳ (suc n) = *-zeroʳ n

*-suc : ∀ m n → m * suc n ≡ m + m * n
*-suc zero    n = refl
*-suc (suc m) n =
  cong suc (trans (cong (n +_) (*-suc m n))
           (trans (sym (+-assoc n m (m * n))) (trans (cong (_+ m * n) (+-comm n m)) (+-assoc m n (m * n)))))

*-comm : ∀ m n → m * n ≡ n * m
*-comm zero    n = sym (*-zeroʳ n)
*-comm (suc m) n = trans (cong (n +_) (*-comm m n)) (sym (*-suc n m))

*-distribʳ-+ : ∀ a b c → (a + b) * c ≡ a * c + b * c
*-distribʳ-+ zero    b c = refl
*-distribʳ-+ (suc a) b c = trans (cong (c +_) (*-distribʳ-+ a b c)) (sym (+-assoc c (a * c) (b * c)))

*-distribˡ-+ : ∀ a b c → a * (b + c) ≡ a * b + a * c
*-distribˡ-+ a b c =
  trans (*-comm a (b + c)) (trans (*-distribʳ-+ b c a) (cong₂ _+_ (*-comm b a) (*-comm c a)))

*-assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
*-assoc zero    b c = refl
*-assoc (suc a) b c = trans (*-distribʳ-+ b (a * b) c) (cong (b * c +_) (*-assoc a b c))

-- a (b c) ≡ b (a c)
*-swap : ∀ a b c → a * (b * c) ≡ b * (a * c)
*-swap a b c = trans (sym (*-assoc a b c)) (trans (cong (_* c) (*-comm a b)) (*-assoc b a c))

------------------------------------------------------------------------
-- Order

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

data Dec (A : Set) : Set where
  yes : A → Dec A
  no  : ¬ A → Dec A

_≤?_ : ∀ m n → Dec (m ≤ n)
zero  ≤? n     = yes z≤n
suc m ≤? zero  = no (λ ())
suc m ≤? suc n with m ≤? n
... | yes p = yes (s≤s p)
... | no ¬p = no (λ { (s≤s p) → ¬p p })

_≟_ : ∀ (m n : Nat) → Dec (m ≡ n)
zero  ≟ zero  = yes refl
zero  ≟ suc n = no (λ ())
suc m ≟ zero  = no (λ ())
suc m ≟ suc n with m ≟ n
... | yes refl = yes refl
... | no ¬p    = no (λ { refl → ¬p refl })

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-reflexive : ∀ {m n} → m ≡ n → m ≤ n
≤-reflexive refl = ≤-refl

-- Chains of equalities and inequalities.
≤-≡ : ∀ {a b c} → a ≤ b → b ≡ c → a ≤ c
≤-≡ p refl = p

≡-≤ : ∀ {a b c} → a ≡ b → b ≤ c → a ≤ c
≡-≤ refl p = p

n≤m+n : ∀ m n → n ≤ m + n
n≤m+n zero    n = ≤-refl
n≤m+n (suc m) n = ≤-trans (n≤m+n m n) (step (m + n))
  where
  step : ∀ k → k ≤ suc k
  step zero    = z≤n
  step (suc k) = s≤s (step k)

+-mono-r : ∀ k {a b} → a ≤ b → k + a ≤ k + b
+-mono-r zero    p = p
+-mono-r (suc k) p = s≤s (+-mono-r k p)

+-mono : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono {a} {b} {c} {d} p q =
  ≤-trans (+-mono-r a q) (≡-≤ (+-comm a d) (≤-≡ (+-mono-r d p) (+-comm d b)))

*-mono-r : ∀ k {a b} → a ≤ b → a * k ≤ b * k
*-mono-r k z≤n     = z≤n
*-mono-r k (s≤s p) = +-mono-r k (*-mono-r k p)

*-mono-l : ∀ k {a b} → a ≤ b → k * a ≤ k * b
*-mono-l k {a} {b} p = ≡-≤ (*-comm k a) (≤-≡ (*-mono-r k p) (*-comm b k))

<-irrefl : ∀ n → ¬ suc n ≤ n
<-irrefl (suc n) (s≤s p) = <-irrefl n p

≰→> : ∀ m n → ¬ m ≤ n → suc n ≤ m
≰→> zero    n       ¬p = ⊥-elim (¬p z≤n)
≰→> (suc m) zero    ¬p = s≤s z≤n
≰→> (suc m) (suc n) ¬p = s≤s (≰→> m n (λ p → ¬p (s≤s p)))

-- A positive factor cancels.
*-cancel : ∀ {k} a b → 1 ≤ k → k * a ≤ k * b → a ≤ b
*-cancel {suc k} a b _ p with a ≤? b
... | yes q = q
... | no ¬q = ⊥-elim (<-irrefl (suc k * b) (≤-trans bigger p))
  where
  bigger : suc (suc k * b) ≤ suc k * a
  bigger = ≤-trans (≡-≤ (cong suc refl) (s≤s (n≤m+n k (suc k * b))))
           (≤-trans (≤-reflexive (sym (*-suc (suc k) b))) (*-mono-l (suc k) (≰→> a b ¬q)))

------------------------------------------------------------------------
-- Vectors and matrices

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

Mat : Nat → Nat → Set
Mat m n = Vec (Vec Nat n) m

dot : ∀ {n} → Vec Nat n → Vec Nat n → Nat
dot []       []       = 0
dot (x ∷ xs) (y ∷ ys) = x * y + dot xs ys

_⊕_ : ∀ {n} → Vec Nat n → Vec Nat n → Vec Nat n
[]       ⊕ []       = []
(x ∷ xs) ⊕ (y ∷ ys) = (x + y) ∷ (xs ⊕ ys)

_⋆_ : ∀ {n} → Nat → Vec Nat n → Vec Nat n
k ⋆ []       = []
k ⋆ (x ∷ xs) = k * x ∷ (k ⋆ xs)

zeros : ∀ n → Vec Nat n
zeros zero    = []
zeros (suc n) = 0 ∷ zeros n

-- A q, and Aᵀ p as the combination of the rows of A with weights p.
_·_ : ∀ {m n} → Mat m n → Vec Nat n → Vec Nat m
[]      · q = []
(r ∷ A) · q = dot r q ∷ (A · q)

_ᵀ·_ : ∀ {m n} → Mat m n → Vec Nat m → Vec Nat n
_ᵀ·_ {n = n} []      []       = zeros n
(r ∷ A) ᵀ· (p ∷ ps) = (p ⋆ r) ⊕ (A ᵀ· ps)

data _≤ᵥ_ : ∀ {n} → Vec Nat n → Vec Nat n → Set where
  []  : [] ≤ᵥ []
  _∷_ : ∀ {n x y} {xs ys : Vec Nat n} → x ≤ y → xs ≤ᵥ ys → (x ∷ xs) ≤ᵥ (y ∷ ys)

dot-zeros : ∀ {n} (q : Vec Nat n) → dot (zeros n) q ≡ 0
dot-zeros []       = refl
dot-zeros (y ∷ ys) = dot-zeros ys

dot-⊕ : ∀ {n} (u v q : Vec Nat n) → dot (u ⊕ v) q ≡ dot u q + dot v q
dot-⊕ []       []       []       = refl
dot-⊕ (x ∷ xs) (y ∷ ys) (z ∷ zs) =
  trans (cong₂ _+_ (*-distribʳ-+ x y z) (dot-⊕ xs ys zs)) (interchange (x * z) (y * z) (dot xs zs) (dot ys zs))

dot-⋆ : ∀ {n} k (u q : Vec Nat n) → dot (k ⋆ u) q ≡ k * dot u q
dot-⋆ k []       []       = sym (*-zeroʳ k)
dot-⋆ k (x ∷ xs) (y ∷ ys) =
  trans (cong₂ _+_ (*-assoc k x y) (dot-⋆ k xs ys)) (sym (*-distribˡ-+ k (x * y) (dot xs ys)))

dot-comm : ∀ {n} (u v : Vec Nat n) → dot u v ≡ dot v u
dot-comm []       []       = refl
dot-comm (x ∷ xs) (y ∷ ys) = cong₂ _+_ (*-comm x y) (dot-comm xs ys)

-- (Aᵀ p) · q ≡ p · (A q): the sums may be exchanged.
transpose : ∀ {m n} (A : Mat m n) p q → dot (A ᵀ· p) q ≡ dot p (A · q)
transpose []      []       q = dot-zeros q
transpose (r ∷ A) (p ∷ ps) q =
  trans (dot-⊕ (p ⋆ r) (A ᵀ· ps) q) (cong₂ _+_ (dot-⋆ p r q) (transpose A ps q))

dot-mono-l : ∀ {n} {u v : Vec Nat n} → u ≤ᵥ v → ∀ q → dot u q ≤ dot v q
dot-mono-l []       []       = z≤n
dot-mono-l (p ∷ ps) (z ∷ zs) = +-mono (*-mono-r z p) (dot-mono-l ps zs)

dot-mono-r : ∀ {n} (p : Vec Nat n) {u v} → u ≤ᵥ v → dot p u ≤ dot p v
dot-mono-r []       []       = z≤n
dot-mono-r (x ∷ xs) (p ∷ ps) = +-mono (*-mono-l x p) (dot-mono-r xs ps)

------------------------------------------------------------------------
-- Feasible points, weak duality and optimality certificates

-- x = q / e with A x ≤ b.
record Primal {m n} (A : Mat m n) (b : Vec Nat m) : Set where
  constructor primal
  field
    q        : Vec Nat n
    e        : Nat
    e>0      : 1 ≤ e
    feasible : A · q ≤ᵥ e ⋆ b

-- y = p / d with Aᵀ y ≥ c.
record Dual {m n} (A : Mat m n) (c : Vec Nat n) : Set where
  constructor dual
  field
    p        : Vec Nat m
    d        : Nat
    d>0      : 1 ≤ d
    feasible : d ⋆ c ≤ᵥ A ᵀ· p

-- Weak duality: c · x ≤ b · y, multiplied out by both denominators.
weak : ∀ {m n} {A : Mat m n} {b c} (x : Primal A b) (y : Dual A c) →
       Dual.d y * dot c (Primal.q x) ≤ Primal.e x * dot b (Dual.p y)
weak {A = A} {b} {c} (primal q e _ fx) (dual p d _ fy) =
  ≡-≤ (sym (dot-⋆ d c q))
  (≤-trans (dot-mono-l fy q)
  (≡-≤ (transpose A p q)
  (≤-≡ (dot-mono-r p fx)
  (trans (dot-comm p (e ⋆ b)) (dot-⋆ e b p)))))

-- A primal and a dual point with equal objectives.
record Certificate {m n} (A : Mat m n) (b : Vec Nat m) (c : Vec Nat n) : Set where
  constructor certificate
  field
    x     : Primal A b
    y     : Dual A c
    tight : Dual.d y * dot c (Primal.q x) ≡ Primal.e x * dot b (Dual.p y)

-- No feasible point has a larger objective than the certified one:
-- c · (q′ / e′) ≤ c · (q / e).
primal-optimal : ∀ {m n} {A : Mat m n} {b c} (C : Certificate A b c) (x′ : Primal A b) →
  Primal.e (Certificate.x C) * dot c (Primal.q x′) ≤ Primal.e x′ * dot c (Primal.q (Certificate.x C))
primal-optimal {c = c} (certificate (primal q e e>0 fx) (dual p d d>0 fy) tight) (primal q′ e′ e′>0 fx′) =
  *-cancel (e * dot c q′) (e′ * dot c q) d>0
    (≡-≤ (*-swap d e (dot c q′))
    (≤-trans (*-mono-l e (weak (primal q′ e′ e′>0 fx′) (dual p d d>0 fy)))
    (≤-reflexive (trans (*-swap e e′ _) (trans (cong (e′ *_) (sym tight)) (*-swap e′ d (dot c q)))))))

-- No dual feasible point has a smaller objective: b · (p / d) ≤ b · (p′ / d′).
dual-optimal : ∀ {m n} {A : Mat m n} {b c} (C : Certificate A b c) (y′ : Dual A c) →
  Dual.d y′ * dot b (Dual.p (Certificate.y C)) ≤ Dual.d (Certificate.y C) * dot b (Dual.p y′)
dual-optimal {b = b} {c} (certificate (primal q e e>0 fx) (dual p d d>0 fy) tight) (dual p′ d′ d′>0 fy′) =
  *-cancel (d′ * dot b p) (d * dot b p′) e>0
    (≡-≤ (trans (*-swap e d′ _) (trans (cong (d′ *_) (sym tight)) (*-swap d′ d (dot c q))))
    (≤-≡ (*-mono-l d (weak (primal q e e>0 fx) (dual p′ d′ d′>0 fy′))) (*-swap d e (dot b p′))))

------------------------------------------------------------------------
-- The checker

_≤ᵥ?_ : ∀ {n} (u v : Vec Nat n) → Dec (u ≤ᵥ v)
[]       ≤ᵥ? []       = yes []
(x ∷ xs) ≤ᵥ? (y ∷ ys) with x ≤? y | xs ≤ᵥ? ys
... | yes p | yes ps = yes (p ∷ ps)
... | no ¬p | _      = no (λ { (p ∷ _) → ¬p p })
... | yes _ | no ¬ps = no (λ { (_ ∷ ps) → ¬ps ps })

-- Accept q / e and p / d only if both are feasible and their objectives agree.
check : ∀ {m n} (A : Mat m n) b c (q : Vec Nat n) e (p : Vec Nat m) d → Maybe (Certificate A b c)
check A b c q e p d with 1 ≤? e | 1 ≤? d | A · q ≤ᵥ? e ⋆ b | d ⋆ c ≤ᵥ? A ᵀ· p | d * dot c q ≟ e * dot b p
... | yes e>0 | yes d>0 | yes fx | yes fy | yes t = just (certificate (primal q e e>0 fx) (dual p d d>0 fy) t)
... | _       | _       | _      | _      | _     = nothing

------------------------------------------------------------------------
-- Signed fractions, for the simplex method

-- m ⊖ n is the integer m - n.
_⊖_ : Nat → Nat → Int
m     ⊖ zero  = pos m
zero  ⊖ suc n = negsuc n
suc m ⊖ suc n = m ⊖ n

negate : Int → Int
negate (pos zero)    = pos zero
negate (pos (suc n)) = negsuc n
negate (negsuc n)    = pos (suc n)

_+ℤ_ : Int → Int → Int
pos m    +ℤ pos n    = pos (m + n)
pos m    +ℤ negsuc n = m ⊖ suc n
negsuc m +ℤ pos n    = n ⊖ suc m
negsuc m +ℤ negsuc n = negsuc (suc (m + n))

abs : Int → Nat
abs (pos n)    = n
abs (negsuc n) = suc n

isNeg : Int → Bool
isNeg (pos _)    = false
isNeg (negsuc _) = true

isPos : Int → Bool
isPos (pos zero)    = false
isPos (pos (suc _)) = true
isPos (negsuc _)    = false

not : Bool → Bool
not true  = false
not false = true

xor : Bool → Bool → Bool
xor true  b = not b
xor false b = b

signed : Bool → Nat → Int
signed true  n = negate (pos n)
signed false n = pos n

_*ℤ_ : Int → Int → Int
a *ℤ b = signed (xor (isNeg a) (isNeg b)) (abs a * abs b)

-- Euclid's algorithm on the builtin remainder, with fuel.
mod : Nat → Nat → Nat
mod a zero    = a
mod a (suc b) = mod-helper 0 b a b

div : Nat → Nat → Nat
div a zero    = 0
div a (suc b) = div-helper 0 b a b

gcd : Nat → Nat → Nat → Nat
gcd zero    a b       = a
gcd (suc f) a zero    = a
gcd (suc f) a (suc b) = gcd f (suc b) (mod a (suc b))

-- num / den with a positive denominator, in lowest terms.
record Q : Set where
  constructor _/_
  field
    num : Int
    den : Nat

open Q using (num; den)

reduce : Int → Nat → Q
reduce a b with gcd (abs a + b) (abs a) b
... | zero  = a / b
... | suc g = signed (isNeg a) (div (abs a) (suc g)) / div b (suc g)

ℚ : Nat → Q
ℚ n = pos n / 1

_+Q_ : Q → Q → Q
(a / b) +Q (c / d) = reduce ((a *ℤ pos d) +ℤ (c *ℤ pos b)) (b * d)

_*Q_ : Q → Q → Q
(a / b) *Q (c / d) = reduce (a *ℤ c) (b * d)

negQ : Q → Q
negQ (a / b) = negate a / b

_-Q_ : Q → Q → Q
q -Q r = q +Q negQ r

-- q / r for r ≠ 0, keeping the denominator positive.
_÷Q_ : Q → Q → Q
(a / b) ÷Q (c / d) = reduce ((a *ℤ pos d) *ℤ signed (isNeg c) 1) (b * abs c)

negQ? posQ? : Q → Bool
negQ? q = isNeg (num q)
posQ? q = isPos (num q)

_<Q_ : Q → Q → Bool
q <Q r = negQ? (q -Q r)

------------------------------------------------------------------------
-- The simplex method

record Row : Set where
  constructor row
  field
    coeffs : List Q
    rhs    : Q

open Row using (coeffs; rhs)

record Tableau : Set where
  constructor tableau
  field
    rows      : List Row
    objective : Row
    basis     : List Nat

open Tableau using (rows; objective; basis)

at : List Q → Nat → Q
at []       j       = ℚ 0
at (x ∷ xs) zero    = x
at (x ∷ xs) (suc j) = at xs j

mapL : ∀ {A B : Set} → (A → B) → List A → List B
mapL f []       = []
mapL f (x ∷ xs) = f x ∷ mapL f xs

zipL : (Q → Q → Q) → List Q → List Q → List Q
zipL f (x ∷ xs) (y ∷ ys) = f x y ∷ zipL f xs ys
zipL f _        _        = []

scaleRow : Q → Row → Row
scaleRow k (row cs r) = row (mapL (k *Q_) cs) (k *Q r)

-- r - k s
subRow : Row → Q → Row → Row
subRow (row cs r) k (row ds s) = row (zipL (λ x y → x -Q (k *Q y)) cs ds) (r -Q (k *Q s))

-- Clear column j of r with the pivot row p.
clear : Nat → Row → Row → Row
clear j p r = subRow r (at (coeffs r) j) p

-- Bland's rule: the first column with a negative reduced cost enters.
entering : List Q → Nat → Maybe Nat
entering []       j = nothing
entering (x ∷ xs) j with negQ? x
... | true  = just j
... | false = entering xs (suc j)

-- The ratio test: among the rows with a positive coefficient in column
-- j, the one with the least rhs / coefficient leaves, the first on ties.
record Choice : Set where
  constructor choice
  field
    at-row : Nat
    ratio  : Q

pick : Nat → Q → Maybe Choice → Maybe Choice
pick i new nothing             = just (choice i new)
pick i new (just (choice k old)) with new <Q old
... | true  = just (choice i new)
... | false = just (choice k old)

leaving : List Row → Nat → Nat → Maybe Choice → Maybe Choice
leaving []       i j best = best
leaving (r ∷ rs) i j best with posQ? (at (coeffs r) j)
... | true  = leaving rs (suc i) j (pick i (rhs r ÷Q at (coeffs r) j) best)
... | false = leaving rs (suc i) j best

pivotRows : List Row → Nat → Nat → Row → List Row
pivotRows []       i       j p = []
pivotRows (r ∷ rs) zero    j p = p ∷ mapL (clear j p) rs
pivotRows (r ∷ rs) (suc i) j p = clear j p r ∷ pivotRows rs i j p

setAt : List Nat → Nat → Nat → List Nat
setAt []       i       v = []
setAt (x ∷ xs) zero    v = v ∷ xs
setAt (x ∷ xs) (suc i) v = x ∷ setAt xs i v

rowAt : List Row → Nat → Row
rowAt []       i       = row [] (ℚ 0)
rowAt (r ∷ rs) zero    = r
rowAt (r ∷ rs) (suc i) = rowAt rs i

-- Pivot on row i and column j: make column j a unit column.
pivot : Tableau → Nat → Nat → Tableau
pivot (tableau rs obj bs) i j = tableau (pivotRows rs i j p) (clear j p obj) (setAt bs i j)
  where
  p : Row
  p = scaleRow (ℚ 1 ÷Q at (coeffs (rowAt rs i)) j) (rowAt rs i)

data Outcome : Set where
  optimal   : Tableau → Outcome
  unbounded : Outcome
  stalled   : Outcome

simplex : Nat → Tableau → Outcome
simplex zero    t = stalled
simplex (suc k) t with entering (coeffs (objective t)) 0
... | nothing = optimal t
... | just j with leaving (rows t) 0 j nothing
...   | nothing           = unbounded
...   | just (choice i _) = simplex k (pivot t i j)

-- The slack form of A x ≤ b, with the slacks as the first basis.
zerosQ : Nat → List Q
zerosQ zero    = []
zerosQ (suc m) = ℚ 0 ∷ zerosQ m

unit : Nat → Nat → List Q
unit i       zero    = []
unit zero    (suc m) = ℚ 1 ∷ zerosQ m
unit (suc i) (suc m) = ℚ 0 ∷ unit i m

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

toList : ∀ {n} → Vec Nat n → List Q
toList []       = []
toList (x ∷ xs) = ℚ x ∷ toList xs

constraintRows : ∀ {k n} → Nat → Nat → Mat k n → Vec Nat k → List Row
constraintRows m i []      []       = []
constraintRows m i (r ∷ A) (v ∷ vs) = row (toList r ++ unit i m) (ℚ v) ∷ constraintRows m (suc i) A vs

slacks : Nat → Nat → List Nat
slacks s zero    = []
slacks s (suc k) = s ∷ slacks (suc s) k

initial : ∀ {m n} → Mat m n → Vec Nat m → Vec Nat n → Tableau
initial {m} {n} A b c =
  tableau (constraintRows m 0 A b) (row (mapL negQ (toList c) ++ zerosQ m) (ℚ 0)) (slacks n m)

-- The primal values of the first n variables: a basic variable takes the
-- rhs of its row, the others are zero. The dual prices are the reduced
-- costs of the slack columns.
position : List Nat → Nat → Nat → Maybe Nat
position []       j i = nothing
position (b ∷ bs) j i with b == j
... | true  = just i
... | false = position bs j (suc i)

primalValues : Tableau → Nat → Nat → List Q
primalValues t j zero    = []
primalValues t j (suc k) with position (basis t) j 0
... | just i  = rhs (rowAt (rows t) i) ∷ primalValues t (suc j) k
... | nothing = ℚ 0 ∷ primalValues t (suc j) k

drop : Nat → List Q → List Q
drop zero    xs       = xs
drop (suc k) []       = []
drop (suc k) (x ∷ xs) = drop k xs

dualValues : Tableau → Nat → List Q
dualValues t n = drop n (coeffs (objective t))

-- Fractions as numerators over the product of their denominators;
-- negative values are rejected.
product : List Q → Nat
product []       = 1
product (q ∷ qs) = den q * product qs

_>>=_ : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= f = nothing
just x  >>= f = f x

scaled : List Q → List Q → Maybe (List Nat)
scaled before []       = just []
scaled before (q ∷ qs) with isNeg (num q)
... | true  = nothing
... | false = scaled (before ++ (q ∷ [])) qs >>= λ ns →
              just (abs (num q) * product before * product qs ∷ ns)

fromList : ∀ n → List Nat → Maybe (Vec Nat n)
fromList zero    []       = just []
fromList (suc n) (x ∷ xs) = fromList n xs >>= λ v → just (x ∷ v)
fromList zero    (_ ∷ _)  = nothing
fromList (suc n) []       = nothing

-- Solve by the simplex method, then hand the result to the checker.
finish : ∀ {m n} (A : Mat m n) b c → Outcome → Maybe (Certificate A b c)
finish {m} {n} A b c (optimal t) =
  scaled [] xs >>= λ qs → scaled [] ys >>= λ ps →
  fromList n qs >>= λ q → fromList m ps >>= λ p →
  check A b c q (product xs) p (product ys)
  where
  xs ys : List Q
  xs = primalValues t 0 n
  ys = dualValues t n
finish A b c unbounded = nothing
finish A b c stalled   = nothing

solve : ∀ {m n} (A : Mat m n) b c → Maybe (Certificate A b c)
solve A b c = finish A b c (simplex 20 (initial A b c))

------------------------------------------------------------------------
-- Example

-- Two products of a glass factory with profits 3 and 5 per batch, sharing
-- the hours of three plants (Hillier and Lieberman's Wyndor Glass):
--
--   maximise 3 x₁ + 5 x₂  subject to  x₁ ≤ 4,  2 x₂ ≤ 12,  3 x₁ + 2 x₂ ≤ 18.
A : Mat 3 2
A = (1 ∷ 0 ∷ []) ∷ (0 ∷ 2 ∷ []) ∷ (3 ∷ 2 ∷ []) ∷ []

b : Vec Nat 3
b = 4 ∷ 12 ∷ 18 ∷ []

c : Vec Nat 2
c = 3 ∷ 5 ∷ []

IsJust : ∀ {X : Set} → Maybe X → Set
IsJust (just _) = ⊤
IsJust nothing  = ⊥

from-just : ∀ {X : Set} (m : Maybe X) → IsJust m → X
from-just (just x) _ = x

-- The simplex method's answer, accepted by the checker.
wyndor : Certificate A b c
wyndor = from-just (solve A b c) tt

-- x = (2, 6) and y = (0, 3/2, 1).
plan : Primal.q (Certificate.x wyndor) ≡ 2 ∷ 6 ∷ []
plan = refl

plan-denominator : Primal.e (Certificate.x wyndor) ≡ 1
plan-denominator = refl

prices : Dual.p (Certificate.y wyndor) ≡ 0 ∷ 3 ∷ 2 ∷ []
prices = refl

prices-denominator : Dual.d (Certificate.y wyndor) ≡ 2
prices-denominator = refl

-- Every feasible plan q′ / e′ earns at most 36 ...
at-most-36 : ∀ (x′ : Primal A b) → 1 * dot c (Primal.q x′) ≤ Primal.e x′ * 36
at-most-36 = primal-optimal wyndor

-- ... and every feasible price vector p′ / d′ values the resources at
-- least at 36: 36 ≤ b · (p′ / d′).
at-least-36 : ∀ (y′ : Dual A c) → Dual.d y′ * 72 ≤ 2 * dot b (Dual.p y′)
at-least-36 = dual-optimal wyndor
