module cellular_automata where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Elementary cellular automata: a row of cells, each alive or dead,
-- updated together from each cell and its two neighbours.
--
-- 1. Rows, rules, and one generation, for a row with dead cells beyond
--    both ends and for a ring of cells.
-- 2. Wolfram's numbering: every rule has a number below 256, and every
--    number below 256 names exactly one rule.
-- 3. Rule 90 is linear: superposing two rows commutes with any number of
--    generations.
-- 4. A rule that is symmetric in its neighbours commutes with mirroring
--    the row.
-- 5. Rule 184, a model of traffic, conserves the number of cars on a
--    ring.

------------------------------------------------------------------------
-- Preliminaries

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {a b c d} → a ≡ b → c ≡ d → f a c ≡ f b d
cong₂ f refl refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

not : Bool → Bool
not true  = false
not false = true

_∧_ _∨_ _xor_ : Bool → Bool → Bool
true  ∧ b = b
false ∧ b = false
true  ∨ b = true
false ∨ b = b
false xor b = b
true  xor b = not b

infixl 6 _xor_

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

infixr 5 _∷_

------------------------------------------------------------------------
-- 1. Rows and rules

-- An elementary rule maps (left, centre, right) to the next centre.
Rule : Set
Rule = Bool → Bool → Bool → Bool

-- The right neighbour of the first cell of a row, or the boundary r.
headOr : ∀ {n} → Bool → Vec Bool n → Bool
headOr r []      = r
headOr r (x ∷ _) = x

-- `go rule l row r` updates `row`, whose outside neighbours are l on the
-- left and r on the right.
go : ∀ {n} → Rule → Bool → Vec Bool n → Bool → Vec Bool n
go rule l []       r = []
go rule l (x ∷ xs) r = rule l x (headOr r xs) ∷ go rule x xs r

-- Beyond both ends of a row the cells are permanently dead.
step : ∀ {n} → Rule → Vec Bool n → Vec Bool n
step rule row = go rule false row false

-- On a ring the last cell is the left neighbour of the first.
lastOr : ∀ {n} → Bool → Vec Bool n → Bool
lastOr l []       = l
lastOr l (x ∷ xs) = lastOr x xs

ring : ∀ {n} → Rule → Vec Bool (suc n) → Vec Bool (suc n)
ring rule (x ∷ xs) = go rule (lastOr x xs) (x ∷ xs) x

iterate : ∀ {A : Set} → Nat → (A → A) → A → A
iterate zero    f a = a
iterate (suc k) f a = iterate k f (f a)

------------------------------------------------------------------------
-- 2. Wolfram's numbering

-- Rule n sends the neighbourhood (l, c, r) to bit 4l + 2c + r of n.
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

-- A list of bits, least significant first, denotes a number.
toN : Bool → Nat
toN false = 0
toN true  = 1

push : Bool → Nat → Nat
push b m = toN b + (m + m)

number′ : ∀ {k} → Vec Bool k → Nat
number′ []       = 0
number′ (b ∷ bs) = push b (number′ bs)

-- The table of a rule, in the order of `index`.
table : Rule → Vec Bool 8
table f = f false false false ∷ f false false true ∷ f false true false ∷
          f false true true ∷ f true false false ∷ f true false true ∷
          f true true false ∷ f true true true ∷ []

number : Rule → Nat
number f = number′ (table f)

-- Reading bits back from a pushed number.
+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

half-double : ∀ m → half (m + m) ≡ m
half-double zero    = refl
half-double (suc m) rewrite +-suc m m = cong suc (half-double m)

odd-double : ∀ m → odd (m + m) ≡ false
odd-double zero    = refl
odd-double (suc m) rewrite +-suc m m = odd-double m

half-push : ∀ b m → half (push b m) ≡ m
half-push false m = half-double m
half-push true  m = half-double′ m
  where
    half-double′ : ∀ m → half (suc (m + m)) ≡ m
    half-double′ zero    = refl
    half-double′ (suc m) rewrite +-suc m m = cong suc (half-double′ m)

odd-push : ∀ b m → odd (push b m) ≡ b
odd-push false m = odd-double m
odd-push true  m = odd-double′ m
  where
    odd-double′ : ∀ m → odd (suc (m + m)) ≡ true
    odd-double′ zero    = refl
    odd-double′ (suc m) rewrite +-suc m m = odd-double′ m

lookup : ∀ {k} → Nat → Vec Bool k → Bool
lookup i       []       = false
lookup zero    (b ∷ bs) = b
lookup (suc i) (b ∷ bs) = lookup i bs

bit-number : ∀ {k} i (bs : Vec Bool k) → bit i (number′ bs) ≡ lookup i bs
bit-number zero    []       = refl
bit-number (suc i) []       = bit-zero i
  where
    bit-zero : ∀ i → bit i 0 ≡ false
    bit-zero zero    = refl
    bit-zero (suc i) = bit-zero i
bit-number zero    (b ∷ bs) = odd-push b (number′ bs)
bit-number (suc i) (b ∷ bs) =
  trans (cong (bit i) (half-push b (number′ bs))) (bit-number i bs)

-- Every rule is the rule of its number.
wolfram-number : ∀ f l c r → wolfram (number f) l c r ≡ f l c r
wolfram-number f l c r = trans (bit-number (index l c r) (table f)) (entry l c r)
  where
    entry : ∀ l c r → lookup (index l c r) (table f) ≡ f l c r
    entry false false false = refl
    entry false false true  = refl
    entry false true  false = refl
    entry false true  true  = refl
    entry true  false false = refl
    entry true  false true  = refl
    entry true  true  false = refl
    entry true  true  true  = refl

-- Every number below 256 is the number of its rule.
infix 4 _<_
data _<_ : Nat → Nat → Set where
  z<s : ∀ {n} → zero < suc n
  s<s : ∀ {m n} → m < n → suc m < suc n

bits : ∀ k → Nat → Vec Bool k
bits zero    n = []
bits (suc k) n = odd n ∷ bits k (half n)

push-split : ∀ n → push (odd n) (half n) ≡ n
push-split zero          = refl
push-split (suc zero)    = refl
push-split (suc (suc n)) =
  trans (cong (λ m → toN (odd n) + m) (+-suc (suc (half n)) (half n)))
        (trans (+-suc (toN (odd n)) (suc (half n + half n)))
               (cong suc (trans (+-suc (toN (odd n)) (half n + half n)) (cong suc (push-split n)))))

half-< : ∀ m n → m < n + n → half m < n
half-< zero          (suc n) p             = z<s
half-< (suc zero)    (suc n) p             = z<s
half-< (suc (suc m)) (suc n) (s<s p) rewrite +-suc n n with p
... | s<s q = s<s (half-< m n q)

pow2 : Nat → Nat
pow2 zero    = 1
pow2 (suc k) = pow2 k + pow2 k

number-bits : ∀ k n → n < pow2 k → number′ (bits k n) ≡ n
number-bits zero    zero    p         = refl
number-bits zero    (suc n) (s<s ())
number-bits (suc k) n       p =
  trans (cong (push (odd n)) (number-bits k (half n) (half-< n (pow2 k) p))) (push-split n)

number-wolfram : ∀ n → n < 256 → number (wolfram n) ≡ n
number-wolfram n p = number-bits 8 n p

------------------------------------------------------------------------
-- 3. Linearity of rule 90

-- Rule 90: each cell becomes the xor of its two neighbours.
rule90 : Rule
rule90 l _ r = l xor r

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

-- Rearranging a sum of four bits, checked on all sixteen cases.
interchange : ∀ a b c d → (a xor b) xor (c xor d) ≡ (a xor c) xor (b xor d)
interchange false false c d = refl
interchange false true  false d = refl
interchange false true  true  false = refl
interchange false true  true  true  = refl
interchange true  false false d = refl
interchange true  false true  false = refl
interchange true  false true  true  = refl
interchange true  true  false false = refl
interchange true  true  false true  = refl
interchange true  true  true  false = refl
interchange true  true  true  true  = refl

headOr-⊕ : ∀ {n} r s (a b : Vec Bool n) → headOr (r xor s) (a ⊕ b) ≡ headOr r a xor headOr s b
headOr-⊕ r s []      []      = refl
headOr-⊕ r s (x ∷ a) (y ∷ b) = refl

go-linear : ∀ {n} l m r s (a b : Vec Bool n) →
  go rule90 (l xor m) (a ⊕ b) (r xor s) ≡ go rule90 l a r ⊕ go rule90 m b s
go-linear l m r s []       []       = refl
go-linear l m r s (x ∷ xs) (y ∷ ys) =
  cong₂ _∷_ (trans (cong ((l xor m) xor_) (headOr-⊕ r s xs ys))
                   (interchange l m (headOr r xs) (headOr s ys)))
            (go-linear x y r s xs ys)

linear : ∀ {n} (a b : Vec Bool n) → step rule90 (a ⊕ b) ≡ step rule90 a ⊕ step rule90 b
linear = go-linear false false false false

-- Superposition survives any number of generations.
linear-forever : ∀ {n} k (a b : Vec Bool n) →
  iterate k (step rule90) (a ⊕ b) ≡ iterate k (step rule90) a ⊕ iterate k (step rule90) b
linear-forever zero    a b = refl
linear-forever (suc k) a b =
  trans (cong (iterate k (step rule90)) (linear a b))
        (linear-forever k (step rule90 a) (step rule90 b))

------------------------------------------------------------------------
-- 4. Mirror symmetry

_∷ʳ_ : ∀ {n} → Vec Bool n → Bool → Vec Bool (suc n)
[]       ∷ʳ y = y ∷ []
(x ∷ xs) ∷ʳ y = x ∷ (xs ∷ʳ y)

reverse : ∀ {n} → Vec Bool n → Vec Bool n
reverse []       = []
reverse (x ∷ xs) = reverse xs ∷ʳ x

Symmetric : Rule → Set
Symmetric rule = ∀ l c r → rule l c r ≡ rule r c l

headOr-∷ʳ : ∀ {n} r (xs : Vec Bool n) y → headOr r (xs ∷ʳ y) ≡ headOr y xs
headOr-∷ʳ r []      y = refl
headOr-∷ʳ r (x ∷ _) y = refl

-- Appending a cell on the right updates the old row against it, and the
-- new cell against the old last cell.
go-∷ʳ : ∀ {n} rule l (xs : Vec Bool n) y r →
  go rule l (xs ∷ʳ y) r ≡ go rule l xs y ∷ʳ rule (lastOr l xs) y r
go-∷ʳ rule l []       y r = refl
go-∷ʳ rule l (x ∷ xs) y r =
  cong₂ _∷_ (cong (rule l x) (headOr-∷ʳ r xs y)) (go-∷ʳ rule x xs y r)

lastOr-∷ʳ : ∀ {n} l (xs : Vec Bool n) y → lastOr l (xs ∷ʳ y) ≡ y
lastOr-∷ʳ l []       y = refl
lastOr-∷ʳ l (x ∷ xs) y = lastOr-∷ʳ x xs y

-- Mirroring the row, and the boundaries, mirrors the next generation.
go-reverse : ∀ {n} rule → Symmetric rule → ∀ l (xs : Vec Bool n) r →
  reverse (go rule l xs r) ≡ go rule r (reverse xs) l
go-reverse rule s l []       r = refl
go-reverse rule s l (x ∷ xs) r =
  trans (cong (_∷ʳ rule l x (headOr r xs)) (go-reverse rule s x xs r))
  (trans (cong (go rule r (reverse xs) x ∷ʳ_) (trans (s l x (headOr r xs)) (cong (λ h → rule h x l) (lemma xs))))
         (sym (go-∷ʳ rule r (reverse xs) x l)))
  where
    -- The cell after x on the left is the last cell of the reversed tail.
    lemma : ∀ {n} (xs : Vec Bool n) → headOr r xs ≡ lastOr r (reverse xs)
    lemma []       = refl
    lemma (y ∷ ys) = sym (lastOr-∷ʳ r (reverse ys) y)

mirror : ∀ {n} rule → Symmetric rule → ∀ (row : Vec Bool n) →
  step rule (reverse row) ≡ reverse (step rule row)
mirror rule s row = sym (go-reverse rule s false row false)

rule90-symmetric : Symmetric rule90
rule90-symmetric false c false = refl
rule90-symmetric false c true  = refl
rule90-symmetric true  c false = refl
rule90-symmetric true  c true  = refl

------------------------------------------------------------------------
-- 5. Traffic: rule 184 conserves cars

-- A car (a live cell) moves right when the cell ahead is free. A cell
-- is occupied next when a car arrives from the left or a car stays.
rule184 : Rule
rule184 l c r = (l ∧ not c) ∨ (c ∧ r)

count : ∀ {n} → Vec Bool n → Nat
count []       = 0
count (x ∷ xs) = toN x + count xs

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-comm : ∀ a b → a + b ≡ b + a
+-comm zero    zero    = refl
+-comm zero    (suc b) = cong suc (+-comm zero b)
+-comm (suc a) b       = trans (cong suc (+-comm a b)) (sym (+-suc b a))

+-cancelʳ : ∀ a b c → a + c ≡ b + c → a ≡ b
+-cancelʳ a b zero    p = trans (sym (+-zero a)) (trans p (+-zero b))
  where
    +-zero : ∀ n → n + 0 ≡ n
    +-zero zero    = refl
    +-zero (suc n) = cong suc (+-zero n)
+-cancelʳ a b (suc c) p =
  +-cancelʳ a b c (suc-injective (trans (sym (+-suc a c)) (trans p (+-suc b c))))
  where
    suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
    suc-injective refl = refl

-- One cell's balance: what the cell holds next, plus the car that leaves
-- it to the right, equals what it holds now plus the car that arrives.
local : ∀ l x r → toN (rule184 l x r) + toN (x ∧ not r) ≡ toN x + toN (l ∧ not x)
local false false r     = refl
local true  false r     = refl
local false true  false = refl
local false true  true  = refl
local true  true  false = refl
local true  true  true  = refl

-- Over a segment with outside neighbours l and e: the cars in the next
-- generation plus those leaving at the right end equal the cars now
-- plus those entering at the left end.
flow : ∀ {n} l x (xs : Vec Bool n) e →
  count (go rule184 l (x ∷ xs) e) + toN (lastOr x xs ∧ not e)
    ≡ count (x ∷ xs) + toN (l ∧ not x)
flow l x [] e =
  trans (cong (_+ toN (x ∧ not e)) (+-comm (toN (rule184 l x e)) 0))
        (trans (local l x e) (cong (_+ toN (l ∧ not x)) (+-comm 0 (toN x))))
flow l x (y ∷ ys) e =
  let R = toN (rule184 l x y)
      G = count (go rule184 x (y ∷ ys) e)
      L = toN (lastOr y ys ∧ not e)
      C = count (y ∷ ys)
  in trans (+-assoc R G L)
     (trans (cong (R +_) (flow x y ys e))
     (trans (sym (+-assoc R C (toN (x ∧ not y))))
     (trans (cong (_+ toN (x ∧ not y)) (+-comm R C))
     (trans (+-assoc C R (toN (x ∧ not y)))
     (trans (cong (C +_) (local l x y))
     (trans (sym (+-assoc C (toN x) (toN (l ∧ not x))))
            (cong (_+ toN (l ∧ not x)) (+-comm C (toN x)))))))))

-- On a ring the car leaving at the right end is the car entering at the
-- left end, so the count never changes.
conserves : ∀ {n} (row : Vec Bool (suc n)) → count (ring rule184 row) ≡ count row
conserves (x ∷ xs) =
  +-cancelʳ (count (ring rule184 (x ∷ xs))) (count (x ∷ xs)) (toN (lastOr x xs ∧ not x))
    (flow (lastOr x xs) x xs x)

conserves-forever : ∀ {n} k (row : Vec Bool (suc n)) →
  count (iterate k (ring rule184) row) ≡ count row
conserves-forever zero    row = refl
conserves-forever (suc k) row =
  trans (conserves-forever k (ring rule184 row)) (conserves row)

------------------------------------------------------------------------
-- Examples

o x : Bool
o = false
x = true

-- A single live cell grows into Sierpiński's triangle under rule 90.
generation₀ : Vec Bool 7
generation₀ = o ∷ o ∷ o ∷ x ∷ o ∷ o ∷ o ∷ []

evolves : iterate 3 (step rule90) generation₀ ≡ x ∷ o ∷ x ∷ o ∷ x ∷ o ∷ x ∷ []
evolves = refl

-- Rule 30 is not linear, and its first steps are irregular.
rule30 : iterate 2 (step (wolfram 30)) generation₀ ≡ o ∷ x ∷ x ∷ o ∷ o ∷ x ∷ o ∷ []
rule30 = refl

-- Rule 184 is Wolfram's number 184, and a jam dissolves on a ring.
traffic : ∀ l c r → wolfram 184 l c r ≡ rule184 l c r
traffic false false false = refl
traffic false false true  = refl
traffic false true  false = refl
traffic false true  true  = refl
traffic true  false false = refl
traffic true  false true  = refl
traffic true  true  false = refl
traffic true  true  true  = refl

jam : Vec Bool 6
jam = x ∷ x ∷ x ∷ o ∷ o ∷ o ∷ []

flows : iterate 3 (ring rule184) jam ≡ o ∷ x ∷ o ∷ x ∷ o ∷ x ∷ []
flows = refl
