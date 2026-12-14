module union_find where

open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Union–find in the quick-find representation: every element points at
-- the representative of its class, `find` reads that pointer, and `union`
-- relabels one class with the other's representative.
--
-- Proved: "same class" is an equivalence relation; after `union a b` the
-- classes are exactly the old classes with those of a and b merged; and
-- the classes built from an edge list are exactly the connected
-- components of the graph, in both directions. Computed: the components
-- of a small graph.

infixr 2 _×_
infixr 1 _⊎_
infix  4 _∈_ _~_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true  then x else y = x
if false then x else y = y

-- Boolean equality of naturals reflects equality.
==-refl : ∀ n → (n == n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero    zero    p = refl
==-sound (suc m) (suc n) p = cong suc (==-sound m n p)
==-sound zero    (suc n) ()
==-sound (suc m) zero    ()

cases : (b : Bool) → b ≡ true ⊎ b ≡ false
cases true  = inj₁ refl
cases false = inj₂ refl

------------------------------------------------------------------------
-- The structure

-- Each element's representative. Elements never mentioned are their own.
UF : Set
UF = Nat → Nat

init : UF
init x = x

find : UF → Nat → Nat
find uf x = uf x

-- Replace the representative `from` by `to`, leaving the others alone.
relabel : Nat → Nat → Nat → Nat
relabel from to r = if r == from then to else r

union : UF → Nat → Nat → UF
union uf a b x = relabel (uf a) (uf b) (uf x)

relabel-hit : ∀ from to r → (r == from) ≡ true → relabel from to r ≡ to
relabel-hit from to r p rewrite p = refl

relabel-miss : ∀ from to r → (r == from) ≡ false → relabel from to r ≡ r
relabel-miss from to r p rewrite p = refl

------------------------------------------------------------------------
-- Same class

_~_ : Nat → Nat → UF → Set
(x ~ y) uf = find uf x ≡ find uf y

~-refl : ∀ uf x → (x ~ x) uf
~-refl uf x = refl

~-sym : ∀ uf x y → (x ~ y) uf → (y ~ x) uf
~-sym uf x y = sym

~-trans : ∀ uf x y z → (x ~ y) uf → (y ~ z) uf → (x ~ z) uf
~-trans uf x y z = trans

-- Union joins a and b.
union-joins : ∀ uf a b → (a ~ b) (union uf a b)
union-joins uf a b with cases (uf b == uf a)
... | inj₁ p = trans (relabel-hit (uf a) (uf b) (uf a) (==-refl (uf a)))
                     (sym (relabel-hit (uf a) (uf b) (uf b) p))
... | inj₂ p = trans (relabel-hit (uf a) (uf b) (uf a) (==-refl (uf a)))
                     (sym (relabel-miss (uf a) (uf b) (uf b) p))

-- Union keeps every old equivalence.
union-keeps : ∀ uf a b x y → (x ~ y) uf → (x ~ y) (union uf a b)
union-keeps uf a b x y p = cong (relabel (uf a) (uf b)) p

-- And it adds nothing else: two elements end up together only if they
-- were together, or one was with a and the other with b.
union-exact : ∀ uf a b x y → (x ~ y) (union uf a b) →
              (x ~ y) uf ⊎ ((x ~ a) uf × (y ~ b) uf) ⊎ ((x ~ b) uf × (y ~ a) uf)
union-exact uf a b x y p with cases (uf x == uf a) | cases (uf y == uf a)
... | inj₁ px | inj₁ py = inj₁ (trans (==-sound _ _ px) (sym (==-sound _ _ py)))
... | inj₁ px | inj₂ py =
  inj₂ (inj₁ (==-sound _ _ px ,
              trans (sym (relabel-miss (uf a) (uf b) (uf y) py))
                    (trans (sym p) (relabel-hit (uf a) (uf b) (uf x) px))))
... | inj₂ px | inj₁ py =
  inj₂ (inj₂ (trans (sym (relabel-miss (uf a) (uf b) (uf x) px))
                    (trans p (relabel-hit (uf a) (uf b) (uf y) py)) ,
              ==-sound _ _ py))
... | inj₂ px | inj₂ py =
  inj₁ (trans (sym (relabel-miss (uf a) (uf b) (uf x) px))
              (trans p (relabel-miss (uf a) (uf b) (uf y) py)))

------------------------------------------------------------------------
-- Connected components

Edge : Set
Edge = Nat × Nat

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

-- Connectivity: the least equivalence relation containing the edges.
data Conn (E : List Edge) : Nat → Nat → Set where
  edge   : ∀ {a b} → (a , b) ∈ E → Conn E a b
  reflᶜ  : ∀ {a} → Conn E a a
  symᶜ   : ∀ {a b} → Conn E a b → Conn E b a
  transᶜ : ∀ {a b c} → Conn E a b → Conn E b c → Conn E a c

weaken : ∀ {e E x y} → Conn E x y → Conn (e ∷ E) x y
weaken (edge m)     = edge (there m)
weaken reflᶜ        = reflᶜ
weaken (symᶜ c)     = symᶜ (weaken c)
weaken (transᶜ c d) = transᶜ (weaken c) (weaken d)

-- Union every edge, last edge first.
build : List Edge → UF
build []             = init
build ((a , b) ∷ E) = union (build E) a b

-- Every edge lies in one class...
edges-joined : ∀ E {a b} → (a , b) ∈ E → (a ~ b) (build E)
edges-joined ((a , b) ∷ E) here = union-joins (build E) a b
edges-joined ((c , d) ∷ E) {a} {b} (there m) =
  union-keeps (build E) c d a b (edges-joined E m)

-- ...so every connected pair is...
build-complete : ∀ E {x y} → Conn E x y → (x ~ y) (build E)
build-complete E (edge m)     = edges-joined E m
build-complete E reflᶜ        = refl
build-complete E (symᶜ c)     = sym (build-complete E c)
build-complete E (transᶜ c d) = trans (build-complete E c) (build-complete E d)

-- ...and every class is connected.
build-sound : ∀ E x y → (x ~ y) (build E) → Conn E x y
build-sound []             x y p = Conn-eq p
  where
  Conn-eq : ∀ {x y} → x ≡ y → Conn [] x y
  Conn-eq refl = reflᶜ
build-sound ((a , b) ∷ E) x y p with union-exact (build E) a b x y p
... | inj₁ q = weaken (build-sound E x y q)
... | inj₂ (inj₁ (xa , yb)) =
  transᶜ (weaken (build-sound E x a xa))
         (transᶜ (edge here) (symᶜ (weaken (build-sound E y b yb))))
... | inj₂ (inj₂ (xb , ya)) =
  transᶜ (weaken (build-sound E x b xb))
         (transᶜ (symᶜ (edge here)) (symᶜ (weaken (build-sound E y a ya))))

-- Hence the final classes are exactly the connected components.
components : ∀ E x y → ((x ~ y) (build E) → Conn E x y) × (Conn E x y → (x ~ y) (build E))
components E x y = build-sound E x y , build-complete E

------------------------------------------------------------------------
-- A small graph: 0 – 1 – 2,  3 – 4,  and 5 alone.

graph : List Edge
graph = (0 , 1) ∷ (1 , 2) ∷ (3 , 4) ∷ []

reps : List Nat
reps = map (find (build graph)) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ [])
  where
  map : (Nat → Nat) → List Nat → List Nat
  map f []       = []
  map f (x ∷ xs) = f x ∷ map f xs

reps-computed : reps ≡ 2 ∷ 2 ∷ 2 ∷ 4 ∷ 4 ∷ 5 ∷ []
reps-computed = refl

-- The proof turns the computed agreement of 0 and 2 into a path.
zero-reaches-two : Conn graph 0 2
zero-reaches-two = build-sound graph 0 2 refl
