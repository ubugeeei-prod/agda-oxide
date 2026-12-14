module sat_solver where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A DPLL SAT solver with unit propagation whose answers carry their
-- proofs. A satisfiable answer comes with an assignment and a proof that it
-- satisfies every clause; an unsatisfiable answer comes with a proof that
-- no assignment does. The solver runs on fuel, and running out is a third,
-- separate answer that claims nothing. The fuel given by `solve` is the
-- number of literal occurrences plus one. Every recursive call assigns a
-- literal of the formula, so that is enough, but this bound is not proved
-- here; the examples below show the solver finishing.

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

infix 3 ¬_
infixr 6 _&&_
infixr 5 _||_
infix 4 _∈_

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

true≢false : true ≡ false → ⊥
true≢false ()

------------------------------------------------------------------------
-- Booleans and their equations

_&&_ : Bool → Bool → Bool
true  && b = b
false && _ = false

_||_ : Bool → Bool → Bool
true  || _ = true
false || b = b

eqB : Bool → Bool → Bool
eqB true  true  = true
eqB false false = true
eqB true  false = false
eqB false true  = false

&&-intro : ∀ {a b} → a ≡ true → b ≡ true → a && b ≡ true
&&-intro refl refl = refl

&&-left : ∀ a {b} → a && b ≡ true → a ≡ true
&&-left true  _ = refl
&&-left false ()

&&-right : ∀ a {b} → a && b ≡ true → b ≡ true
&&-right true  e = e
&&-right false ()

||-left : ∀ {a} b → a ≡ true → a || b ≡ true
||-left b refl = refl

||-false : ∀ a {b} → a || b ≡ false → b ≡ false
||-false false e = e
||-false true  ()

eqB-refl : ∀ b → eqB b b ≡ true
eqB-refl true  = refl
eqB-refl false = refl

eqB-sound : ∀ a b → eqB a b ≡ true → a ≡ b
eqB-sound true  true  _ = refl
eqB-sound false false _ = refl
eqB-sound true  false ()
eqB-sound false true  ()

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero    zero    _ = refl
==-sound (suc m) (suc n) e = cong suc (==-sound m n e)
==-sound zero    (suc n) ()
==-sound (suc m) zero    ()

------------------------------------------------------------------------
-- Formulas in conjunctive normal form and their meaning

-- The literal `x ↦ b` asks variable x to have the value b.
record Lit : Set where
  constructor _↦_
  field
    var : Nat
    val : Bool

open Lit using (var; val)

Clause : Set
Clause = List Lit

CNF : Set
CNF = List Clause

Assignment : Set
Assignment = Nat → Bool

data Any {A : Set} (P : A → Set) : List A → Set where
  here  : ∀ {x xs} → P x → Any P (x ∷ xs)
  there : ∀ {x xs} → Any P xs → Any P (x ∷ xs)

data All {A : Set} (P : A → Set) : List A → Set where
  []  : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

-- A literal holds when its variable has its value; a clause holds when
-- one of its literals does; a formula holds when all its clauses do.
SatL : Assignment → Lit → Set
SatL ρ l = ρ (var l) ≡ val l

SatC : Assignment → Clause → Set
SatC ρ C = Any (SatL ρ) C

SatF : Assignment → CNF → Set
SatF ρ φ = All (SatC ρ) φ

Unsatisfiable : CNF → Set
Unsatisfiable φ = ∀ ρ → ¬ SatF ρ φ

all-∈ : ∀ {A : Set} {P : A → Set} {x xs} → All P xs → x ∈ xs → P x
all-∈ (p ∷ ps) here      = p
all-∈ (p ∷ ps) (there i) = all-∈ ps i

------------------------------------------------------------------------
-- Assigning a literal simplifies the formula

any : (Lit → Bool) → Clause → Bool
any p []       = false
any p (k ∷ ks) = p k || any p ks

-- `isLit l k`: k is the literal l itself.
isLit : Lit → Lit → Bool
isLit l k = (var k == var l) && eqB (val k) (val l)

-- Remove every literal on the variable of l. Applied to a clause that
-- does not contain l, this removes the opposite literal.
strip : Lit → Clause → Clause
strip l []      = []
strip l (k ∷ C) with var k == var l
... | true  = strip l C
... | false = k ∷ strip l C

-- Drop the clauses that l satisfies and strip the rest.
assign : Lit → CNF → CNF
assign l []      = []
assign l (C ∷ φ) with any (isLit l) C
... | true  = assign l φ
... | false = strip l C ∷ assign l φ

-- Make l true and leave every other variable alone.
extend : Lit → Assignment → Assignment
extend l ρ x with x == var l
... | true  = val l
... | false = ρ x

extend-hit : ∀ l ρ x → (x == var l) ≡ true → extend l ρ x ≡ val l
extend-hit l ρ x e with x == var l
... | true  = refl
... | false = ⊥-elim (true≢false (sym e))

extend-miss : ∀ l ρ x → (x == var l) ≡ false → extend l ρ x ≡ ρ x
extend-miss l ρ x e rewrite e = refl

------------------------------------------------------------------------
-- The two directions of simplification

-- Upward: a model of the simplified formula, extended by l, is a model of
-- the original formula.
any-isLit : ∀ ρ l C → any (isLit l) C ≡ true → SatC (extend l ρ) C
any-isLit ρ l [] ()
any-isLit ρ l (k ∷ C) e with isLit l k in hit
... | true  = here (trans (extend-hit l ρ (var k) (&&-left (var k == var l) hit))
                          (sym (eqB-sound (val k) (val l) (&&-right (var k == var l) hit))))
... | false = there (any-isLit ρ l C e)

strip-up : ∀ ρ l C → SatC ρ (strip l C) → SatC (extend l ρ) C
strip-up ρ l (k ∷ C) s with var k == var l in v
strip-up ρ l (k ∷ C) s         | true  = there (strip-up ρ l C s)
strip-up ρ l (k ∷ C) (here p)  | false = here (trans (extend-miss l ρ (var k) v) p)
strip-up ρ l (k ∷ C) (there s) | false = there (strip-up ρ l C s)

assign-up : ∀ ρ l φ → SatF ρ (assign l φ) → SatF (extend l ρ) φ
assign-up ρ l [] [] = []
assign-up ρ l (C ∷ φ) s with any (isLit l) C in a
assign-up ρ l (C ∷ φ) s        | true  = any-isLit ρ l C a ∷ assign-up ρ l φ s
assign-up ρ l (C ∷ φ) (c ∷ cs) | false = strip-up ρ l C c ∷ assign-up ρ l φ cs

-- Downward: a model of the original formula in which l holds is a model of
-- the simplified formula.
-- Two literals on one variable that both hold have the same value.
vals-agree : ∀ ρ l k → SatL ρ l → SatL ρ k → (var k == var l) ≡ true → eqB (val k) (val l) ≡ true
vals-agree ρ l k pl pk v rewrite trans (sym pk) (trans (cong ρ (==-sound (var k) (var l) v)) pl) =
  eqB-refl (val l)

-- The `with` below also abstracts `var k == var l` in the type of `none`.
strip-down : ∀ ρ l C → SatL ρ l → any (isLit l) C ≡ false → SatC ρ C → SatC ρ (strip l C)
strip-down ρ l (k ∷ C) pl none s with var k == var l in v
strip-down ρ l (k ∷ C) pl none (here pk)  | true  =
  ⊥-elim (true≢false (trans (sym (||-left (any (isLit l) C) (vals-agree ρ l k pl pk v))) none))
strip-down ρ l (k ∷ C) pl none (there s)  | true  =
  strip-down ρ l C pl (||-false (eqB (val k) (val l)) none) s
strip-down ρ l (k ∷ C) pl none (here pk)  | false = here pk
strip-down ρ l (k ∷ C) pl none (there s)  | false = there (strip-down ρ l C pl none s)

assign-down : ∀ ρ l φ → SatL ρ l → SatF ρ φ → SatF ρ (assign l φ)
assign-down ρ l [] pl [] = []
assign-down ρ l (C ∷ φ) pl (c ∷ cs) with any (isLit l) C in a
... | true  = assign-down ρ l φ pl cs
... | false = strip-down ρ l C pl a c ∷ assign-down ρ l φ pl cs

------------------------------------------------------------------------
-- Every assignment satisfies a literal or its negation

not : Bool → Bool
not true  = false
not false = true

flip : Lit → Lit
flip (x ↦ b) = x ↦ not b

either : ∀ ρ l → (SatL ρ l → ⊥) → SatL ρ (flip l)
either ρ (x ↦ true)  n with ρ x
... | true  = ⊥-elim (n refl)
... | false = refl
either ρ (x ↦ false) n with ρ x
... | true  = refl
... | false = ⊥-elim (n refl)

-- Whether ρ satisfies a literal is decidable.
data Dec (A : Set) : Set where
  yes : A → Dec A
  no  : ¬ A → Dec A

satL? : ∀ ρ l → Dec (SatL ρ l)
satL? ρ (x ↦ b) with ρ x | b
... | true  | true  = yes refl
... | false | false = yes refl
... | true  | false = no (λ ())
... | false | true  = no (λ ())

------------------------------------------------------------------------
-- The solver

data Result (φ : CNF) : Set where
  sat         : (ρ : Assignment) → SatF ρ φ → Result φ
  unsat       : Unsatisfiable φ → Result φ
  out-of-fuel : Result φ

-- An empty clause, anywhere, makes the formula unsatisfiable.
find-empty : (φ : CNF) → Maybe ([] ∈ φ)
find-empty []             = nothing
find-empty ([] ∷ φ)       = just here
find-empty ((k ∷ C) ∷ φ) with find-empty φ
... | just i  = just (there i)
... | nothing = nothing

empty-unsat : ∀ {φ} → [] ∈ φ → Unsatisfiable φ
empty-unsat i ρ s with all-∈ s i
... | ()

-- A unit clause forces its literal.
find-unit : (φ : CNF) → Maybe (Σ Lit (λ l → (l ∷ []) ∈ φ))
find-unit []                  = nothing
find-unit ((l ∷ []) ∷ φ)      = just (l , here)
find-unit ([] ∷ φ)            with find-unit φ
... | just (l , i) = just (l , there i)
... | nothing      = nothing
find-unit ((k ∷ j ∷ C) ∷ φ)  with find-unit φ
... | just (l , i) = just (l , there i)
... | nothing      = nothing

unit-forced : ∀ {ρ φ l} → (l ∷ []) ∈ φ → SatF ρ φ → SatL ρ l
unit-forced i s with all-∈ s i
... | here p = p

-- Lift an answer for the simplified formula, once l is known to hold in
-- every model.
lift-forced : ∀ φ l → (∀ ρ → SatF ρ φ → SatL ρ l) → Result (assign l φ) → Result φ
lift-forced φ l f (sat ρ s)   = sat (extend l ρ) (assign-up ρ l φ s)
lift-forced φ l f (unsat u)   = unsat (λ ρ s → u ρ (assign-down ρ l φ (f ρ s) s))
lift-forced φ l f out-of-fuel = out-of-fuel

dpll   : Nat → (φ : CNF) → Result φ
split  : Nat → (φ : CNF) → Lit → Result φ
split₂ : Nat → (φ : CNF) → (l : Lit) → Unsatisfiable (assign l φ) → Result φ

dpll n       []      = sat (λ _ → false) []
dpll zero    (C ∷ φ) = out-of-fuel
dpll (suc n) (C ∷ φ) with find-empty (C ∷ φ)
... | just i  = unsat (empty-unsat i)
... | nothing with find-unit (C ∷ φ)
...   | just (l , i) =
          lift-forced (C ∷ φ) l (λ ρ s → unit-forced i s) (dpll n (assign l (C ∷ φ)))
...   | nothing with C
...     | []    = out-of-fuel
...     | k ∷ ks = split n ((k ∷ ks) ∷ φ) k

-- Branch on l: try l, and if that fails, its negation.
split n φ l with dpll n (assign l φ)
... | sat ρ s     = sat (extend l ρ) (assign-up ρ l φ s)
... | out-of-fuel = out-of-fuel
... | unsat u     = split₂ n φ l u

split₂ n φ l u with dpll n (assign (flip l) φ)
... | sat ρ s     = sat (extend (flip l) ρ) (assign-up ρ (flip l) φ s)
... | out-of-fuel = out-of-fuel
... | unsat u′    = unsat refute
  where
  refute : Unsatisfiable φ
  refute ρ s with satL? ρ l
  ... | yes p = u ρ (assign-down ρ l φ p s)
  ... | no  n = u′ ρ (assign-down ρ (flip l) φ (either ρ l n) s)

size : CNF → Nat
size []      = 0
size (C ∷ φ) = length C + size φ
  where
  length : Clause → Nat
  length []      = 0
  length (_ ∷ ks) = suc (length ks)

solve : (φ : CNF) → Result φ
solve φ = dpll (suc (size φ)) φ

------------------------------------------------------------------------
-- Answers without their proofs, for display

data Verdict : Set where
  satisfiable   : List Bool → Verdict
  unsatisfiable : Verdict
  gave-up       : Verdict

-- The values of the variables 0, …, n - 1.
values : Nat → Assignment → List Bool
values n ρ = go n 0
  where
  go : Nat → Nat → List Bool
  go zero    i = []
  go (suc k) i = ρ i ∷ go k (suc i)

verdict : ∀ {φ} → Nat → Result φ → Verdict
verdict n (sat ρ _)   = satisfiable (values n ρ)
verdict n (unsat _)   = unsatisfiable
verdict n out-of-fuel = gave-up

-- A computed `unsatisfiable` verdict is a proof of unsatisfiability.
refutation : ∀ {φ} n (r : Result φ) → verdict n r ≡ unsatisfiable → Unsatisfiable φ
refutation n (unsat u) refl = u

-- A computed `satisfiable` verdict gives a model.
model : ∀ {φ} n (r : Result φ) {vs} → verdict n r ≡ satisfiable vs → Σ Assignment (λ ρ → SatF ρ φ)
model n (sat ρ s) refl = ρ , s

------------------------------------------------------------------------
-- Examples

-- (x₀ ∨ x₁) ∧ (¬x₀ ∨ x₂) ∧ (¬x₁ ∨ ¬x₂) ∧ ¬x₂: unit propagation sets x₂
-- false, which forces x₀ false and then x₁ true.
small : CNF
small = ((0 ↦ true) ∷ (1 ↦ true) ∷ [])
      ∷ ((0 ↦ false) ∷ (2 ↦ true) ∷ [])
      ∷ ((1 ↦ false) ∷ (2 ↦ false) ∷ [])
      ∷ ((2 ↦ false) ∷ [])
      ∷ []

small-solved : verdict 3 (solve small) ≡ satisfiable (false ∷ true ∷ false ∷ [])
small-solved = refl

-- The pigeonhole principle for three pigeons and two holes. Variable
-- 2 i + j says that pigeon i sits in hole j.
p : Nat → Nat → Nat
p i j = 2 * i + j

pigeons : CNF
pigeons =
  ((p 0 0 ↦ true) ∷ (p 0 1 ↦ true) ∷ []) ∷
  ((p 1 0 ↦ true) ∷ (p 1 1 ↦ true) ∷ []) ∷
  ((p 2 0 ↦ true) ∷ (p 2 1 ↦ true) ∷ []) ∷
  ((p 0 0 ↦ false) ∷ (p 1 0 ↦ false) ∷ []) ∷
  ((p 0 0 ↦ false) ∷ (p 2 0 ↦ false) ∷ []) ∷
  ((p 1 0 ↦ false) ∷ (p 2 0 ↦ false) ∷ []) ∷
  ((p 0 1 ↦ false) ∷ (p 1 1 ↦ false) ∷ []) ∷
  ((p 0 1 ↦ false) ∷ (p 2 1 ↦ false) ∷ []) ∷
  ((p 1 1 ↦ false) ∷ (p 2 1 ↦ false) ∷ []) ∷
  []

-- The solver's run is the proof: no assignment puts three pigeons into
-- two holes without sharing.
pigeonhole : Unsatisfiable pigeons
pigeonhole = refutation 6 (solve pigeons) refl

-- Two-colouring a triangle is impossible; two-colouring a path of three
-- vertices is not. Variable v says that vertex v is red.
differ : Nat → Nat → CNF
differ u v = ((u ↦ true) ∷ (v ↦ true) ∷ []) ∷ ((u ↦ false) ∷ (v ↦ false) ∷ []) ∷ []

_++_ : CNF → CNF → CNF
[]      ++ ψ = ψ
(C ∷ φ) ++ ψ = C ∷ (φ ++ ψ)

triangle : CNF
triangle = differ 0 1 ++ (differ 1 2 ++ differ 0 2)

triangle-uncolourable : Unsatisfiable triangle
triangle-uncolourable = refutation 3 (solve triangle) refl

path : CNF
path = differ 0 1 ++ differ 1 2

path-coloured : verdict 3 (solve path) ≡ satisfiable (true ∷ false ∷ true ∷ [])
path-coloured = refl

-- Without fuel the solver says so instead of guessing.
no-fuel : verdict 6 (dpll 0 pigeons) ≡ gave-up
no-fuel = refl
