module smt_solver where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A small SMT solver for equality with uninterpreted functions, in the
-- lazy DPLL(T) style. Propositional variables stand for equations between
-- ground terms. A DPLL core with proof-carrying simplification proposes an
-- assignment of the atoms; a congruence-closure theory solver either
-- builds a model of the resulting equations and disequations or refutes
-- them, and a refuted assignment is excluded by a blocking clause.
--
-- Proved: a `sat` answer carries a model of the theory (a domain and an
-- interpretation of every symbol) and an assignment that satisfies the
-- formula and agrees with the model on every atom; an `unsat` answer
-- carries a proof that no model and assignment do. The theory solver's
-- rules are proved to be consequences of the equations, and its term
-- model is proved to satisfy the literals it accepts. Not proved: that
-- the closure and the loop finish within their fuel. Running out yields
-- `unknown`, which claims nothing.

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

&&-intro : ∀ {a b} → a ≡ true → b ≡ true → a && b ≡ true
&&-intro refl refl = refl

&&-left : ∀ a {b} → a && b ≡ true → a ≡ true
&&-left true  _ = refl
&&-left false ()

&&-right : ∀ a {b} → a && b ≡ true → b ≡ true
&&-right true  e = e
&&-right false ()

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

-- Decide each Boolean comparison once. The same evidence will justify
-- both a failed SAT split and a blocking clause in the theory loop.
not : Bool → Bool
not true  = false
not false = true

flip : Lit → Lit
flip (x ↦ b) = x ↦ not b

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

cmp : (a b : Bool) → (a ≡ not b) ⊎ (a ≡ b)
cmp true  true  = inj₂ refl
cmp false false = inj₂ refl
cmp true  false = inj₁ refl
cmp false true  = inj₁ refl

extend : Lit → Assignment → Assignment
extend l ρ x with x == var l
... | true  = val l
... | false = ρ x

hit : ∀ l ρ x → (x == var l) ≡ true → extend l ρ x ≡ val l
hit l ρ x e rewrite e = refl

miss : ∀ l ρ x → (x == var l) ≡ false → extend l ρ x ≡ ρ x
miss l ρ x e rewrite e = refl

opposite : ∀ b → ¬ b ≡ not b
opposite true  ()
opposite false ()

-- A clause is either already satisfied or leaves a residual clause.
-- An upward map extends models. A downward map restricts models in
-- which l already holds, so a failed branch really is impossible.
data Residual (l : Lit) (C : Clause) : Set where
  done : (∀ ρ → SatC (extend l ρ) C) → Residual l C
  keep : (D : Clause) →
         (∀ ρ → SatC ρ D → SatC (extend l ρ) C) →
         (∀ ρ → SatL ρ l → SatC ρ C → SatC ρ D) → Residual l C

reduce : ∀ l C → Residual l C
reduce l [] = keep [] (λ ρ ()) (λ ρ p s → s)
reduce l (k ∷ C) with var k == var l in v | cmp (val k) (val l) | reduce l C
... | true | inj₂ same | _ = done λ ρ → here (trans (hit l ρ (var k) v) (sym same))
... | _ | _ | done up = done λ ρ → there (up ρ)
... | true | inj₁ diff | keep D up down = keep D (λ ρ s → there (up ρ s)) drop
  where
  drop : ∀ ρ → SatL ρ l → SatC ρ (k ∷ C) → SatC ρ D
  drop ρ pl (there s) = down ρ pl s
  drop ρ pl (here pk) = ⊥-elim (opposite (val l)
    (trans (sym pl) (trans (sym (cong ρ (==-sound (var k) (var l) v))) (trans pk diff))))
... | false | _ | keep D up down = keep (k ∷ D) lift lower
  where
  lift : ∀ ρ → SatC ρ (k ∷ D) → SatC (extend l ρ) (k ∷ C)
  lift ρ (here p)  = here (trans (miss l ρ (var k) v) p)
  lift ρ (there s) = there (up ρ s)

  lower : ∀ ρ → SatL ρ l → SatC ρ (k ∷ C) → SatC ρ (k ∷ D)
  lower ρ pl (here p)  = here p
  lower ρ pl (there s) = there (down ρ pl s)

data Simplified (l : Lit) (φ : CNF) : Set where
  reduced : (ψ : CNF) →
            (∀ ρ → SatF ρ ψ → SatF (extend l ρ) φ) →
            (∀ ρ → SatL ρ l → SatF ρ φ → SatF ρ ψ) → Simplified l φ

assign : ∀ l φ → Simplified l φ
assign l [] = reduced [] (λ ρ _ → []) (λ ρ p _ → [])
assign l (C ∷ φ) with reduce l C | assign l φ
... | done sat | reduced ψ up down =
  reduced ψ (λ ρ s → sat ρ ∷ up ρ s) (λ ρ p → λ { (c ∷ cs) → down ρ p cs })
... | keep D f g | reduced ψ up down =
  reduced (D ∷ ψ) (λ ρ → λ { (d ∷ ds) → f ρ d ∷ up ρ ds })
                  (λ ρ p → λ { (c ∷ cs) → g ρ p c ∷ down ρ p cs })

------------------------------------------------------------------------
-- DPLL gives priority to an empty clause, then to the first unit clause.

data Result (φ : CNF) : Set where
  sat : (ρ : Assignment) → SatF ρ φ → Result φ
  unsat : Unsatisfiable φ → Result φ
  out-of-fuel : Result φ

data Hint (φ : CNF) : Set where
  conflict : Unsatisfiable φ → Hint φ
  force : ∀ l → (∀ ρ → SatF ρ φ → SatL ρ l) → Hint φ
  branch : Hint φ

no-empty : ∀ {φ} → Unsatisfiable ([] ∷ φ)
no-empty ρ (() ∷ _)

hint : ∀ φ → Hint φ
hint [] = branch
hint ([] ∷ φ) = conflict no-empty
hint (C ∷ φ) with hint φ
... | conflict u = conflict λ ρ → λ { (c ∷ cs) → u ρ cs }
hint ((l ∷ []) ∷ φ) | _ = force l λ ρ → λ { (here p ∷ _) → p }
hint (C ∷ φ) | force l f = force l λ ρ → λ { (c ∷ cs) → f ρ cs }
hint (C ∷ φ) | branch = branch

-- On failure of the chosen literal, try its opposite only if the
-- literal was not forced by a unit clause.
Reject : CNF → Lit → Set
Reject φ l = ∀ ρ → SatF ρ φ → ¬ SatL ρ l

both-fail : ∀ {φ} l → Reject φ l → Reject φ (flip l) → Unsatisfiable φ
both-fail (x ↦ b) left right ρ s with cmp (ρ x) b
... | inj₁ p = right ρ s p
... | inj₂ p = left ρ s p

dpll : Nat → ∀ φ → Result φ
try : Nat → ∀ φ l → (Reject φ l → Result φ) → Result φ

dpll n [] = sat (λ _ → false) []
dpll zero (C ∷ φ) = out-of-fuel
dpll (suc n) ([] ∷ φ) = unsat no-empty
dpll (suc n) φ@((k ∷ C) ∷ cs) with hint φ
... | conflict u = unsat u
... | force l f = try n φ l λ no → unsat λ ρ s → no ρ s (f ρ s)
... | branch = try n φ k λ left →
               try n φ (flip k) λ right →
               unsat (both-fail k left right)

try n φ l fail with assign l φ
... | reduced ψ up down with dpll n ψ
...   | sat ρ s = sat (extend l ρ) (up ρ s)
...   | unsat u = fail λ ρ s p → u ρ (down ρ p s)
...   | out-of-fuel = out-of-fuel

len : ∀ {A : Set} → List A → Nat
len []       = 0
len (_ ∷ xs) = suc (len xs)

size : CNF → Nat
size []      = 0
size (C ∷ φ) = len C + size φ

solve : (φ : CNF) → Result φ
solve φ = dpll (suc (size φ)) φ


------------------------------------------------------------------------
-- The theory: equality with uninterpreted functions

-- Ground terms: constants and unary function symbols, both numbered.
data Term : Set where
  con : Nat → Term
  app : Nat → Term → Term

eqT : Term → Term → Bool
eqT (con m)   (con n)   = m == n
eqT (app f t) (app g u) = (f == g) && eqT t u
eqT (con _)   (app _ _) = false
eqT (app _ _) (con _)   = false

==-refl : ∀ n → (n == n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

eqT-sound : ∀ t u → eqT t u ≡ true → t ≡ u
eqT-sound (con m)   (con n)   e rewrite ==-sound m n e = refl
eqT-sound (app f t) (app g u) e
  rewrite ==-sound f g (&&-left (f == g) e) | eqT-sound t u (&&-right (f == g) e) = refl
eqT-sound (con _)   (app _ _) ()
eqT-sound (app _ _) (con _)   ()

eqT-refl : ∀ t → eqT t t ≡ true
eqT-refl (con n)   = ==-refl n
eqT-refl (app f t) = &&-intro (==-refl f) (eqT-refl t)

eqT-false : ∀ t u → eqT t u ≡ false → ¬ t ≡ u
eqT-false t .t e refl = true≢false (trans (sym (eqT-refl t)) e)

-- A model interprets the constants and function symbols in any domain.
record Model : Set₁ where
  field
    D : Set
    κ : Nat → D
    F : Nat → D → D

eval : (M : Model) → Term → Model.D M
eval M (con n)   = Model.κ M n
eval M (app f t) = Model.F M f (eval M t)

-- An equation, and a theory literal: an equation or its negation.
record Eqn : Set where
  constructor _≐_
  field
    lhs rhs : Term

data TLit : Set where
  tl : Term → Term → Bool → TLit

HoldsE : Model → Eqn → Set
HoldsE M (t ≐ u) = eval M t ≡ eval M u

Holds : Model → TLit → Set
Holds M (tl t u true)  = eval M t ≡ eval M u
Holds M (tl t u false) = ¬ eval M t ≡ eval M u

eqs : List TLit → List Eqn
eqs []                 = []
eqs (tl t u true  ∷ L) = (t ≐ u) ∷ eqs L
eqs (tl t u false ∷ L) = eqs L

holds-eqs : ∀ M L → All (Holds M) L → All (HoldsE M) (eqs L)
holds-eqs M []                 []       = []
holds-eqs M (tl t u true  ∷ L) (h ∷ hs) = h ∷ holds-eqs M L hs
holds-eqs M (tl t u false ∷ L) (h ∷ hs) = holds-eqs M L hs

------------------------------------------------------------------------
-- Congruence closure by ground rewriting

-- A rule a ≐ b rewrites a to b. It is entailed by equations E when every
-- model of E equates its sides.
Rules : Set
Rules = List Eqn

Entailed : List Eqn → Eqn → Set₁
Entailed E (a ≐ b) = ∀ M → All (HoldsE M) E → eval M a ≡ eval M b

data Ents (E : List Eqn) : Rules → Set₁ where
  []  : Ents E []
  _∷_ : ∀ {r R} → Entailed E r → Ents E R → Ents E (r ∷ R)

ents-∈ : ∀ {E R r} → Ents E R → r ∈ R → Entailed E r
ents-∈ (p ∷ ps) here      = p
ents-∈ (p ∷ ps) (there i) = ents-∈ ps i

own : ∀ E {e} → e ∈ E → Entailed E e
own E {t ≐ u} i M h = all-∈ h i

found : ∀ {a t b R} → a ≡ t → (t ≐ b) ∈ (a ≐ b) ∷ R
found refl = here

lookup : (t : Term) (R : Rules) → Maybe (Σ Term (λ b → (t ≐ b) ∈ R))
lookup t []            = nothing
lookup t ((a ≐ b) ∷ R) with eqT a t in e
... | true  = just (b , found (eqT-sound a t e))
... | false with lookup t R
...   | just (b′ , i) = just (b′ , there i)
...   | nothing       = nothing

-- Follow rules from t, at most k times.
find : Rules → Nat → Term → Term
find R zero    t = t
find R (suc k) t with lookup t R
... | just (b , _) = find R k b
... | nothing      = t

-- Normalise the argument first, then the head, so congruent terms meet.
norm : Rules → Term → Term
norm R (con n)   = find R (len R) (con n)
norm R (app f t) = find R (len R) (app f (norm R t))

-- Under entailed rules, following and normalising keep a term's value in
-- every model of E.
find-sound : ∀ {E} R → Ents E R → ∀ M → All (HoldsE M) E → ∀ k t →
             eval M (find R k t) ≡ eval M t
find-sound R ents M h zero    t = refl
find-sound R ents M h (suc k) t with lookup t R
... | just (b , i) = trans (find-sound R ents M h k b) (sym (ents-∈ ents i M h))
... | nothing      = refl

norm-sound : ∀ {E} R → Ents E R → ∀ M → All (HoldsE M) E → ∀ t →
             eval M (norm R t) ≡ eval M t
norm-sound R ents M h (con n)   = find-sound R ents M h (len R) (con n)
norm-sound R ents M h (app f t) =
  trans (find-sound R ents M h (len R) (app f (norm R t)))
        (cong (Model.F M f) (norm-sound R ents M h t))

-- The term model of a rule set: the values are terms, and each symbol
-- normalises what it builds, so every term evaluates to its normal form.
termModel : Rules → Model
termModel R = record
  { D = Term
  ; κ = λ n → find R (len R) (con n)
  ; F = λ f d → find R (len R) (app f d)
  }

eval-term : ∀ R t → eval (termModel R) t ≡ norm R t
eval-term R (con n)   = refl
eval-term R (app f t) = cong (λ d → find R (len R) (app f d)) (eval-term R t)

-- Rule sets that E entails.
Closed : List Eqn → Set₁
Closed E = Σ Rules (Ents E)

record Step (E : List Eqn) : Set₁ where
  constructor step
  field
    rules   : Closed E
    changed : Bool

-- One equation: if its sides have different normal forms, add a rule
-- from one to the other.
add : ∀ E → Closed E → (e : Eqn) → Entailed E e → Step E
add E (R , ents) (t ≐ u) p with eqT (norm R t) (norm R u)
... | true  = step (R , ents) false
... | false = step ((norm R t ≐ norm R u) ∷ R , new ∷ ents) true
  where
  new : Entailed E (norm R t ≐ norm R u)
  new M h = trans (norm-sound R ents M h t) (trans (p M h) (sym (norm-sound R ents M h u)))

-- One pass over the equations.
pass : ∀ E → Closed E → (xs : List Eqn) → (∀ {e} → e ∈ xs → Entailed E e) → Step E
pass E C []       ok = step C false
pass E C (e ∷ xs) ok with add E C e (ok here)
... | step C′ c with pass E C′ xs (λ i → ok (there i))
...   | step C″ c′ = step C″ (c || c′)

-- Passes until nothing changes, at most k of them.
close : Nat → ∀ E → Closed E → Closed E
close zero    E C = C
close (suc k) E C with pass E C E (own E)
... | step C′ true  = close k E C′
... | step C′ false = C′

------------------------------------------------------------------------
-- The theory solver

-- What the term model says about the literals xs, a suffix of L.
data Check (R : Rules) (L : List TLit) (xs : List TLit) : Set where
  holds   : All (Holds (termModel R)) xs → Check R L xs
  clash   : ∀ t u → tl t u false ∈ L → eqT (norm R t) (norm R u) ≡ true → Check R L xs
  open-eq : Check R L xs

prepend : ∀ {R L x xs} → Holds (termModel R) x → Check R L xs → Check R L (x ∷ xs)
prepend h (holds hs)      = holds (h ∷ hs)
prepend h (clash t u i e) = clash t u i e
prepend h open-eq         = open-eq

check : ∀ R L xs → (∀ {x} → x ∈ xs → x ∈ L) → Check R L xs
check R L []               sub = holds []
check R L (tl t u true ∷ xs) sub with eqT (norm R t) (norm R u) in e
... | true  = prepend (trans (eval-term R t) (trans (eqT-sound _ _ e) (sym (eval-term R u))))
                      (check R L xs (λ i → sub (there i)))
... | false = open-eq
check R L (tl t u false ∷ xs) sub with eqT (norm R t) (norm R u) in e
... | true  = clash t u (sub here) e
... | false = prepend (λ q → eqT-false (norm R t) (norm R u) e
                                (trans (sym (eval-term R t)) (trans q (eval-term R u))))
                      (check R L xs (λ i → sub (there i)))

data TResult (L : List TLit) : Set₁ where
  consistent   : (M : Model) → All (Holds M) L → TResult L
  inconsistent : (∀ M → ¬ All (Holds M) L) → TResult L
  unknown      : TResult L

tsize : Term → Nat
tsize (con _)   = 1
tsize (app _ t) = suc (tsize t)

lsize : List TLit → Nat
lsize []             = 0
lsize (tl t u _ ∷ L) = tsize t + tsize u + lsize L

-- Close the equations of L, then read every literal in the term model.
-- `consistent` gives a model, `inconsistent` refutes every model; a
-- closure cut short by its fuel ends in `unknown`, never in a claim.
theory : (L : List TLit) → TResult L
theory L with close (suc (lsize L)) (eqs L) ([] , [])
... | R , ents with check R L L (λ i → i)
...   | holds hs        = consistent (termModel R) hs
...   | open-eq         = unknown
...   | clash t u i e   = inconsistent refute
  where
  refute : ∀ M → ¬ All (Holds M) L
  refute M hs = all-∈ hs i
    (trans (sym (norm-sound R ents M (holds-eqs M L hs) t))
    (trans (cong (eval M) (eqT-sound (norm R t) (norm R u) e))
           (norm-sound R ents M (holds-eqs M L hs) u)))

------------------------------------------------------------------------
-- DPLL(T): the SAT core proposes, the theory disposes

-- Propositional variable i stands for atom i. An assignment of the
-- atoms gives one theory literal per atom.
tlits-from : Nat → List Eqn → Assignment → List TLit
tlits-from i []             ρ = []
tlits-from i ((t ≐ u) ∷ as) ρ = tl t u (ρ i) ∷ tlits-from (suc i) as ρ

tlits : List Eqn → Assignment → List TLit
tlits = tlits-from 0

-- The clause that rules out exactly the atom values of ρ₀.
block-from : Nat → List Eqn → Assignment → Clause
block-from i []       ρ₀ = []
block-from i (_ ∷ as) ρ₀ = (i ↦ not (ρ₀ i)) ∷ block-from (suc i) as ρ₀

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

subst : ∀ {A : Set} (P : A → Set) {x y} → x ≡ y → P x → P y
subst P refl p = p

-- Either ρ differs from ρ₀ on an atom, and satisfies the blocking clause,
-- or it gives the same theory literals.
differs : ∀ i as ρ ρ₀ → SatC ρ (block-from i as ρ₀) ⊎ (tlits-from i as ρ ≡ tlits-from i as ρ₀)
differs i []             ρ ρ₀ = inj₂ refl
differs i ((t ≐ u) ∷ as) ρ ρ₀ with cmp (ρ i) (ρ₀ i)
... | inj₁ p = inj₁ (here p)
... | inj₂ p with differs (suc i) as ρ ρ₀
...   | inj₁ s = inj₁ (there s)
...   | inj₂ e = inj₂ (cong₂ (λ b r → tl t u b ∷ r) p e)

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

++-all : ∀ {A : Set} {P : A → Set} {xs ys} → All P xs → All P ys → All P (xs ++ ys)
++-all []       qs = qs
++-all (p ∷ ps) qs = p ∷ ++-all ps qs

all-++ˡ : ∀ {A : Set} {P : A → Set} xs {ys} → All P (xs ++ ys) → All P xs
all-++ˡ []       ps       = []
all-++ˡ (x ∷ xs) (p ∷ ps) = p ∷ all-++ˡ xs ps

-- A formula φ over the atoms holds in a model M under ρ when ρ satisfies
-- φ and M satisfies the theory literals of ρ.
data SMT (as : List Eqn) (φ : CNF) : Set₁ where
  sat     : (M : Model) (ρ : Assignment) → SatF ρ φ → All (Holds M) (tlits as ρ) → SMT as φ
  unsat   : (∀ M ρ → SatF ρ φ → ¬ All (Holds M) (tlits as ρ)) → SMT as φ
  unknown : SMT as φ

-- The blocking clauses bs are valid: every model satisfies them.
dpllt : ∀ as φ → Nat → (bs : CNF) →
        (∀ M ρ → All (Holds M) (tlits as ρ) → SatF ρ bs) → SMT as φ
dpllt as φ zero    bs v = unknown
dpllt as φ (suc n) bs v with solve (φ ++ bs)
... | out-of-fuel = unknown
... | unsat u     = unsat (λ M ρ s h → u ρ (++-all s (v M ρ h)))
... | sat ρ s with theory (tlits as ρ)
...   | consistent M h = sat M ρ (all-++ˡ φ s) h
...   | unknown        = unknown
...   | inconsistent r = dpllt as φ n (block-from 0 as ρ ∷ bs) v′
  where
  v′ : ∀ M ρ′ → All (Holds M) (tlits as ρ′) → SatF ρ′ (block-from 0 as ρ ∷ bs)
  v′ M ρ′ h with differs 0 as ρ′ ρ
  ... | inj₁ c = c ∷ v M ρ′ h
  ... | inj₂ e = ⊥-elim (r M (subst (λ L → All (Holds M) L) e h))

pow2 : Nat → Nat
pow2 zero    = 1
pow2 (suc n) = pow2 n + pow2 n

-- Each round blocks one assignment of the atoms, so 2ⁿ + 1 rounds are
-- enough for n atoms; that bound is not proved here.
smt : ∀ as φ → SMT as φ
smt as φ = dpllt as φ (suc (pow2 (len as))) [] (λ M ρ h → [])

------------------------------------------------------------------------
-- Answers without their proofs, for display

data Verdict : Set where
  satisfiable   : List Bool → Verdict
  unsatisfiable : Verdict
  gave-up       : Verdict

values : Nat → Nat → Assignment → List Bool
values zero    i ρ = []
values (suc k) i ρ = ρ i ∷ values k (suc i) ρ

verdict : ∀ {as φ} → SMT as φ → Verdict
verdict {as} (sat M ρ _ _) = satisfiable (values (len as) 0 ρ)
verdict (unsat _)          = unsatisfiable
verdict unknown            = gave-up

refutation : ∀ {as φ} (r : SMT as φ) → verdict r ≡ unsatisfiable →
             ∀ M ρ → SatF ρ φ → ¬ All (Holds M) (tlits as ρ)
refutation (unsat u) refl = u

------------------------------------------------------------------------
-- Examples

a b c : Term
a = con 0
b = con 1
c = con 2

f : Term → Term
f = app 0

f^ : Nat → Term → Term
f^ zero    t = t
f^ (suc n) t = f (f^ n t)

-- f³(a) = a and f⁵(a) = a force f(a) = a. The closure finds f(f(a)) = a
-- from the first two, then f(a) = a, so the disequality clashes.
loops : List Eqn
loops = (f^ 3 a ≐ a) ∷ (f^ 5 a ≐ a) ∷ (f a ≐ a) ∷ []

loops-φ : CNF
loops-φ = ((0 ↦ true) ∷ []) ∷ ((1 ↦ true) ∷ []) ∷ ((2 ↦ false) ∷ []) ∷ []

loops-unsat : verdict (smt loops loops-φ) ≡ unsatisfiable
loops-unsat = refl

-- The run is a proof about every model: if f³(a) = a and f⁵(a) = a, then
-- f(a) = a cannot fail.
fixed-point : ∀ M → eval M (f^ 3 a) ≡ eval M a → eval M (f^ 5 a) ≡ eval M a →
              ¬ ¬ eval M (f a) ≡ eval M a
fixed-point M p q n =
  refutation (smt loops loops-φ) refl M ρ
    (here refl ∷ (here refl ∷ (here refl ∷ []))) (p ∷ (q ∷ (n ∷ [])))
  where
  ρ : Assignment
  ρ 2 = false
  ρ _ = true

-- (a = b ∨ a = c) ∧ f(a) ≠ f(b). The SAT core first proposes a = b, which
-- congruence refutes; the blocking clause leads it to a = c, a ≠ b.
choice : List Eqn
choice = (a ≐ b) ∷ (f a ≐ f b) ∷ (a ≐ c) ∷ []

choice-φ : CNF
choice-φ = ((0 ↦ true) ∷ (2 ↦ true) ∷ []) ∷ ((1 ↦ false) ∷ []) ∷ []

choice-sat : verdict (smt choice choice-φ) ≡ satisfiable (false ∷ false ∷ true ∷ [])
choice-sat = refl

-- Transitivity with a congruence: a = b, b = c and f(a) ≠ f(c) clash.
chain : List Eqn
chain = (a ≐ b) ∷ (b ≐ c) ∷ (f a ≐ f c) ∷ []

chain-φ : CNF
chain-φ = ((0 ↦ true) ∷ []) ∷ ((1 ↦ true) ∷ []) ∷ ((2 ↦ false) ∷ []) ∷ []

chain-unsat : verdict (smt chain chain-φ) ≡ unsatisfiable
chain-unsat = refl
