module minimum_spanning_tree where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Minimum spanning forests by Kruskal's algorithm: sort the edges by
-- weight, then take each edge whose endpoints lie in different trees of
-- the forest built so far, tracking the trees with union–find.
--
-- Proved, for every weighted graph: the result uses only edges of the
-- graph; it is a forest, because each chosen edge joins vertices that
-- the earlier chosen edges did not connect; it spans the graph, since the
-- endpoints of every edge are connected in it; and it satisfies the path
-- optimality condition: the endpoints of every edge (u, v, w) are joined
-- in the forest by edges of weight at most w. That condition is the
-- classical characterisation of minimum spanning forests; the exchange
-- argument from it to minimal total weight is not proved here. Computed:
-- the forest of a sample graph, and that no spanning forest of it is
-- lighter, by exhaustive search over its edge subsets.

infixr 2 _×_
infixr 1 _⊎_
infix  0 if_then_else_
infix  4 _∈_ _~_ _≤_ _⊆_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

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
-- Weighted edges and connectivity

-- An edge between u and v of weight w.
Edge : Set
Edge = Nat × Nat × Nat

weight : Edge → Nat
weight (_ , _ , w) = w

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

_⊆_ : List Edge → List Edge → Set
T ⊆ T' = ∀ {e} → e ∈ T → e ∈ T'

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

-- Connectivity: the least equivalence relation containing the edges.
data Conn (T : List Edge) : Nat → Nat → Set where
  edge   : ∀ {a b w} → (a , b , w) ∈ T → Conn T a b
  reflᶜ  : ∀ {a} → Conn T a a
  symᶜ   : ∀ {a b} → Conn T a b → Conn T b a
  transᶜ : ∀ {a b c} → Conn T a b → Conn T b c → Conn T a c

-- Connectivity through edges of weight at most b only.
data ConnBelow (T : List Edge) (b : Nat) : Nat → Nat → Set where
  edge   : ∀ {u v w} → (u , v , w) ∈ T → w ≤ b → ConnBelow T b u v
  reflᶜ  : ∀ {a} → ConnBelow T b a a
  symᶜ   : ∀ {a c} → ConnBelow T b a c → ConnBelow T b c a
  transᶜ : ∀ {a c d} → ConnBelow T b a c → ConnBelow T b c d → ConnBelow T b a d

conn-mono : ∀ {T T' x y} → T ⊆ T' → Conn T x y → Conn T' x y
conn-mono sub (edge m)     = edge (sub m)
conn-mono sub reflᶜ        = reflᶜ
conn-mono sub (symᶜ c)     = symᶜ (conn-mono sub c)
conn-mono sub (transᶜ c d) = transᶜ (conn-mono sub c) (conn-mono sub d)

-- If every edge of T weighs at most b, connections in T stay below b.
conn-below : ∀ {T T' b x y} → (∀ {e} → e ∈ T → weight e ≤ b) → T ⊆ T' →
             Conn T x y → ConnBelow T' b x y
conn-below light sub (edge m)     = edge (sub m) (light m)
conn-below light sub reflᶜ        = reflᶜ
conn-below light sub (symᶜ c)     = symᶜ (conn-below light sub c)
conn-below light sub (transᶜ c d) = transᶜ (conn-below light sub c) (conn-below light sub d)

-- Union every edge of a forest, newest edge first.
build : List Edge → UF
build []                 = init
build ((a , b , _) ∷ T) = union (build T) a b

edges-joined : ∀ T {a b w} → (a , b , w) ∈ T → (a ~ b) (build T)
edges-joined ((a , b , w) ∷ T) here = union-joins (build T) a b
edges-joined ((c , d , _) ∷ T) {a} {b} (there m) =
  union-keeps (build T) c d a b (edges-joined T m)

build-complete : ∀ T {x y} → Conn T x y → (x ~ y) (build T)
build-complete T (edge m)     = edges-joined T m
build-complete T reflᶜ        = refl
build-complete T (symᶜ c)     = sym (build-complete T c)
build-complete T (transᶜ c d) = trans (build-complete T c) (build-complete T d)

build-sound : ∀ T x y → (x ~ y) (build T) → Conn T x y
build-sound [] x y p = from-eq p
  where
  from-eq : ∀ {x y} → x ≡ y → Conn [] x y
  from-eq refl = reflᶜ
build-sound ((a , b , w) ∷ T) x y p with union-exact (build T) a b x y p
... | inj₁ q = weaken (build-sound T x y q)
  where
  weaken : ∀ {x y} → Conn T x y → Conn ((a , b , w) ∷ T) x y
  weaken = conn-mono there
... | inj₂ (inj₁ (xa , yb)) =
  transᶜ (conn-mono there (build-sound T x a xa))
         (transᶜ (edge here) (symᶜ (conn-mono there (build-sound T y b yb))))
... | inj₂ (inj₂ (xb , ya)) =
  transᶜ (conn-mono there (build-sound T x b xb))
         (transᶜ (symᶜ (edge here)) (symᶜ (conn-mono there (build-sound T y a ya))))

------------------------------------------------------------------------
-- Sorting edges by weight

leq : Nat → Nat → Bool
leq zero    n       = true
leq (suc m) zero    = false
leq (suc m) (suc n) = leq m n

leq-cases : ∀ m n → (leq m n ≡ true × m ≤ n) ⊎ (leq m n ≡ false × n ≤ m)
leq-cases zero    n       = inj₁ (refl , z≤n)
leq-cases (suc m) zero    = inj₂ (refl , z≤n)
leq-cases (suc m) (suc n) with leq-cases m n
... | inj₁ (e , p) = inj₁ (e , s≤s p)
... | inj₂ (e , p) = inj₂ (e , s≤s p)

insert : Edge → List Edge → List Edge
insert e []       = e ∷ []
insert e (f ∷ fs) = if leq (weight e) (weight f) then e ∷ f ∷ fs else f ∷ insert e fs

sort : List Edge → List Edge
sort []       = []
sort (e ∷ es) = insert e (sort es)

-- Sorted: each edge weighs at most every later one.
data Sorted : List Edge → Set where
  []  : Sorted []
  _∷_ : ∀ {e es} → (∀ {f} → f ∈ es → weight e ≤ weight f) → Sorted es → Sorted (e ∷ es)

insert-∈ : ∀ {x} e fs → x ∈ insert e fs → x ≡ e ⊎ x ∈ fs
insert-∈ e []       here = inj₁ refl
insert-∈ e (f ∷ fs) m with leq-cases (weight e) (weight f)
insert-∈ e (f ∷ fs) m | inj₁ (t , _) rewrite t with m
... | here    = inj₁ refl
... | there n = inj₂ n
insert-∈ e (f ∷ fs) m | inj₂ (t , _) rewrite t with m
... | here    = inj₂ here
... | there n with insert-∈ e fs n
...   | inj₁ q = inj₁ q
...   | inj₂ q = inj₂ (there q)

∈-insert : ∀ {x} e fs → x ≡ e ⊎ x ∈ fs → x ∈ insert e fs
∈-insert e [] (inj₁ refl) = here
∈-insert e (f ∷ fs) m with leq-cases (weight e) (weight f)
∈-insert e (f ∷ fs) (inj₁ refl)      | inj₁ (t , _) rewrite t = here
∈-insert e (f ∷ fs) (inj₂ n)         | inj₁ (t , _) rewrite t = there n
∈-insert e (f ∷ fs) (inj₁ refl)      | inj₂ (t , _) rewrite t = there (∈-insert e fs (inj₁ refl))
∈-insert e (f ∷ fs) (inj₂ here)      | inj₂ (t , _) rewrite t = here
∈-insert e (f ∷ fs) (inj₂ (there n)) | inj₂ (t , _) rewrite t = there (∈-insert e fs (inj₂ n))

insert-sorted : ∀ e fs → Sorted fs → Sorted (insert e fs)
insert-sorted e []       [] = (λ ()) ∷ []
insert-sorted e (f ∷ fs) (lo ∷ s) with leq-cases (weight e) (weight f)
... | inj₁ (t , e≤f) rewrite t = below ∷ (lo ∷ s)
  where
  below : ∀ {x} → x ∈ f ∷ fs → weight e ≤ weight x
  below here      = e≤f
  below (there m) = ≤-trans e≤f (lo m)
... | inj₂ (t , f≤e) rewrite t = below ∷ insert-sorted e fs s
  where
  below : ∀ {x} → x ∈ insert e fs → weight f ≤ weight x
  below m with insert-∈ e fs m
  ... | inj₁ refl = f≤e
  ... | inj₂ n    = lo n

sort-sorted : ∀ es → Sorted (sort es)
sort-sorted []       = []
sort-sorted (e ∷ es) = insert-sorted e (sort es) (sort-sorted es)

sort-⊆ : ∀ es → sort es ⊆ es
sort-⊆ (e ∷ es) m with insert-∈ e (sort es) m
... | inj₁ refl = here
... | inj₂ n    = there (sort-⊆ es n)

⊆-sort : ∀ es → es ⊆ sort es
⊆-sort (e ∷ es) here      = ∈-insert e (sort es) (inj₁ refl)
⊆-sort (e ∷ es) (there m) = ∈-insert e (sort es) (inj₂ (⊆-sort es m))

------------------------------------------------------------------------
-- Kruskal's algorithm

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : (P → ⊥) → Dec P

suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-inj refl = refl

nat-eq : (m n : Nat) → Dec (m ≡ n)
nat-eq zero    zero    = yes refl
nat-eq zero    (suc n) = no (λ ())
nat-eq (suc m) zero    = no (λ ())
nat-eq (suc m) (suc n) with nat-eq m n
... | yes p = yes (cong suc p)
... | no ¬p = no (λ q → ¬p (suc-inj q))

-- The forest so far, newest edge first, and the edges still to consider.
grow : List Edge → List Edge → List Edge
grow T []                   = T
grow T ((u , v , w) ∷ es) with nat-eq (find (build T) u) (find (build T) v)
... | yes _ = grow T es
... | no _  = grow ((u , v , w) ∷ T) es

kruskal : List Edge → List Edge
kruskal g = grow [] (sort g)

-- A forest: each edge joins vertices not connected by the edges before it.
data Forest : List Edge → Set where
  []  : Forest []
  _∷_ : ∀ {u v w T} → (Conn T u v → ⊥) → Forest T → Forest ((u , v , w) ∷ T)

grow-forest : ∀ T es → Forest T → Forest (grow T es)
grow-forest T []                 f = f
grow-forest T ((u , v , w) ∷ es) f with nat-eq (find (build T) u) (find (build T) v)
... | yes _ = grow-forest T es f
... | no ne = grow-forest _ es ((λ c → ne (build-complete T c)) ∷ f)

grow-keeps : ∀ T es → T ⊆ grow T es
grow-keeps T []                 m = m
grow-keeps T ((u , v , w) ∷ es) m with nat-eq (find (build T) u) (find (build T) v)
... | yes _ = grow-keeps T es m
... | no _  = grow-keeps _ es (there m)

grow-uses : ∀ T es {e} → e ∈ grow T es → e ∈ T ⊎ e ∈ es
grow-uses T []                 m = inj₁ m
grow-uses T ((u , v , w) ∷ es) m with nat-eq (find (build T) u) (find (build T) v)
... | yes _ with grow-uses T es m
...   | inj₁ n = inj₁ n
...   | inj₂ n = inj₂ (there n)
grow-uses T ((u , v , w) ∷ es) m | no _ with grow-uses _ es m
...   | inj₁ here      = inj₂ here
...   | inj₁ (there n) = inj₁ n
...   | inj₂ n         = inj₂ (there n)

-- Every edge (u, v, w) still to consider ends up with u and v joined by
-- forest edges of weight at most w: either the earlier, lighter edges
-- already joined them, or the edge itself is taken.
grow-optimal : ∀ T es → Sorted es → (∀ {t e} → t ∈ T → e ∈ es → weight t ≤ weight e) →
               ∀ {u v w} → (u , v , w) ∈ es → ConnBelow (grow T es) w u v
grow-optimal T ((a , b , c) ∷ es) (lo ∷ s) bound m
  with nat-eq (find (build T) a) (find (build T) b)
grow-optimal T ((a , b , c) ∷ es) (lo ∷ s) bound here | yes eq =
  conn-below (λ t → bound t here) (grow-keeps T es) (build-sound T a b eq)
grow-optimal T ((a , b , c) ∷ es) (lo ∷ s) bound (there m) | yes _ =
  grow-optimal T es s (λ t e → bound t (there e)) m
grow-optimal T ((a , b , c) ∷ es) (lo ∷ s) bound here | no _ =
  edge (grow-keeps _ es here) ≤-refl
grow-optimal T ((a , b , c) ∷ es) (lo ∷ s) bound (there m) | no _ =
  grow-optimal _ es s bound' m
  where
  bound' : ∀ {t e} → t ∈ (a , b , c) ∷ T → e ∈ es → weight t ≤ weight e
  bound' here      e = lo e
  bound' (there t) e = bound t (there e)

below-conn : ∀ {T b x y} → ConnBelow T b x y → Conn T x y
below-conn (edge m _)   = edge m
below-conn reflᶜ        = reflᶜ
below-conn (symᶜ c)     = symᶜ (below-conn c)
below-conn (transᶜ c d) = transᶜ (below-conn c) (below-conn d)

------------------------------------------------------------------------
-- The theorems for Kruskal's forest of a graph g

kruskal-subgraph : ∀ g → kruskal g ⊆ g
kruskal-subgraph g m with grow-uses [] (sort g) m
... | inj₁ ()
... | inj₂ n = sort-⊆ g n

kruskal-forest : ∀ g → Forest (kruskal g)
kruskal-forest g = grow-forest [] (sort g) []

kruskal-optimal : ∀ g {u v w} → (u , v , w) ∈ g → ConnBelow (kruskal g) w u v
kruskal-optimal g m = grow-optimal [] (sort g) (sort-sorted g) (λ ()) (⊆-sort g m)

-- The forest connects exactly what the graph connects.
kruskal-spans : ∀ g {x y} → Conn g x y → Conn (kruskal g) x y
kruskal-spans g (edge m)     = below-conn (kruskal-optimal g m)
kruskal-spans g reflᶜ        = reflᶜ
kruskal-spans g (symᶜ c)     = symᶜ (kruskal-spans g c)
kruskal-spans g (transᶜ c d) = transᶜ (kruskal-spans g c) (kruskal-spans g d)

kruskal-within : ∀ g {x y} → Conn (kruskal g) x y → Conn g x y
kruskal-within g = conn-mono (kruskal-subgraph g)

------------------------------------------------------------------------
-- Computed

--   0 –4– 1,  0 –1– 2,  1 –2– 2,  1 –5– 3,  2 –3– 3
sample : List Edge
sample = (0 , 1 , 4) ∷ (0 , 2 , 1) ∷ (1 , 2 , 2) ∷ (1 , 3 , 5) ∷ (2 , 3 , 3) ∷ []

forest-computed : kruskal sample ≡ (2 , 3 , 3) ∷ (1 , 2 , 2) ∷ (0 , 2 , 1) ∷ []
forest-computed = refl

-- Exhaustive search: the lightest edge subset that is a forest and
-- connects the endpoints of every edge of the sample.
_&&_ : Bool → Bool → Bool
true  && b = b
false && b = false

not : Bool → Bool
not true  = false
not false = true

total : List Edge → Nat
total []              = 0
total ((_ , _ , w) ∷ T) = w + total T

-- For the search only, union–find over the table of the four vertices'
-- representatives, so that each subset is processed once.
table : List Edge → List Nat
table []                 = 0 ∷ 1 ∷ 2 ∷ 3 ∷ []
table ((a , b , _) ∷ T) = joinT (table T)
  where
  at : List Nat → Nat → Nat
  at []       n       = n
  at (r ∷ rs) zero    = r
  at (r ∷ rs) (suc n) = at rs n
  relabelAll : Nat → Nat → List Nat → List Nat
  relabelAll from to []       = []
  relabelAll from to (r ∷ rs) = relabel from to r ∷ relabelAll from to rs
  joinT : List Nat → List Nat
  joinT t = relabelAll (at t a) (at t b) t

findT : List Edge → Nat → Nat
findT T x = at (table T) x
  where
  at : List Nat → Nat → Nat
  at []       n       = n
  at (r ∷ rs) zero    = r
  at (r ∷ rs) (suc n) = at rs n

isForest : List Edge → Bool
isForest []                 = true
isForest ((u , v , _) ∷ T) = not (findT T u == findT T v) && isForest T

spans : List Edge → List Edge → Bool
spans S []                 = true
spans S ((u , v , _) ∷ g) = (findT S u == findT S v) && spans S g

subsets : List Edge → List (List Edge)
subsets []       = [] ∷ []
subsets (e ∷ es) = withAll (subsets es)
  where
  withAll : List (List Edge) → List (List Edge)
  withAll []       = []
  withAll (S ∷ Ss) = (e ∷ S) ∷ S ∷ withAll Ss

min : Nat → Nat → Nat
min m n = if leq m n then m else n

-- 100 stands for "no candidate yet"; every subset here weighs less.
-- The rest of the search is passed once, so it is computed once.
consider : Bool → Nat → Nat → Nat
consider true  w rest = min w rest
consider false w rest = rest

lightest : List Edge → List (List Edge) → Nat
lightest g []       = 100
lightest g (S ∷ Ss) = consider (isForest S && spans S g) (total S) (lightest g Ss)

exhaustive : lightest sample (subsets sample) ≡ total (kruskal sample)
exhaustive = refl

weight-computed : total (kruskal sample) ≡ 6
weight-computed = refl
