module graph_search where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Breadth-first and depth-first search as one worklist algorithm: take a
-- vertex from the frontier, skip it if it was visited, otherwise visit it
-- and schedule its successors. Breadth-first search appends them to the
-- frontier, a queue; depth-first search prepends them, a stack.
--
-- The loop carries its invariants: every visited or scheduled vertex has
-- a path from the source, and every successor of a visited vertex is
-- visited or scheduled. Proved, for both disciplines: when the frontier
-- empties, the visited vertices are exactly the vertices reachable from
-- the source, each with a path as evidence. Fuel bounds the loop and
-- running out is reported as a separate answer, not as a result; the
-- samples below compute to completed searches, which is not proved in
-- general. Computed: the visiting orders of both searches, and a route
-- read off the proof of reachability.

infixr 5 _++_
infixr 2 _×_
infixr 1 _⊎_
infix  4 _∈_
infix  3 ¬_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : ¬ P → Dec P

_++_ : List Nat → List Nat → List Nat
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

data _∈_ (x : Nat) : List Nat → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

∈-++ˡ : ∀ {x xs ys} → x ∈ xs → x ∈ xs ++ ys
∈-++ˡ here      = here
∈-++ˡ (there m) = there (∈-++ˡ m)

∈-++ʳ : ∀ {x} xs {ys} → x ∈ ys → x ∈ xs ++ ys
∈-++ʳ []       m = m
∈-++ʳ (_ ∷ xs) m = there (∈-++ʳ xs m)

∈-split : ∀ {x} xs {ys} → x ∈ xs ++ ys → x ∈ xs ⊎ x ∈ ys
∈-split []       m         = inj₂ m
∈-split (_ ∷ xs) here      = inj₁ here
∈-split (_ ∷ xs) (there m) with ∈-split xs m
... | inj₁ n = inj₁ (there n)
... | inj₂ n = inj₂ n

suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-inj refl = refl

nat-eq : (m n : Nat) → Dec (m ≡ n)
nat-eq zero    zero    = yes refl
nat-eq zero    (suc n) = no (λ ())
nat-eq (suc m) zero    = no (λ ())
nat-eq (suc m) (suc n) with nat-eq m n
... | yes p = yes (cong suc p)
... | no ¬p = no (λ q → ¬p (suc-inj q))

member? : ∀ x xs → Dec (x ∈ xs)
member? x []       = no (λ ())
member? x (y ∷ xs) with nat-eq x y
... | yes refl = yes here
... | no x≢y with member? x xs
...   | yes m = yes (there m)
...   | no ¬m = no (λ { here → x≢y refl ; (there m) → ¬m m })

------------------------------------------------------------------------
-- Graphs and paths

-- A graph gives each vertex its list of successors.
Graph : Set
Graph = Nat → List Nat

data Path (g : Graph) : Nat → Nat → Set where
  []   : ∀ {v} → Path g v v
  _∷_  : ∀ {u w v} → w ∈ g u → Path g w v → Path g u v

-- Extend a path by one edge at its end.
snoc : ∀ {g s u w} → Path g s u → w ∈ g u → Path g s w
snoc []       e = e ∷ []
snoc (d ∷ ps) e = d ∷ snoc ps e

-- The vertices along a path.
route : ∀ {g u v} → Path g u v → List Nat
route {u = u} []                 = u ∷ []
route {u = u} (_∷_ {w = w} _ ps) = u ∷ route ps

-- A set closed under successors holds everything reachable from inside.
closed-reach : ∀ {g V u v} → (∀ {x w} → x ∈ V → w ∈ g x → w ∈ V) →
               u ∈ V → Path g u v → v ∈ V
closed-reach cl u∈ []       = u∈
closed-reach cl u∈ (e ∷ ps) = closed-reach cl (cl u∈ e) ps

------------------------------------------------------------------------
-- The worklist search, for any scheduling discipline

module Search (g : Graph) (s : Nat)
  (schedule : List Nat → List Nat → List Nat)
  (keep-old : ∀ {x} rest new → x ∈ rest → x ∈ schedule rest new)
  (keep-new : ∀ {x} rest new → x ∈ new → x ∈ schedule rest new)
  (from     : ∀ {x} rest new → x ∈ schedule rest new → x ∈ rest ⊎ x ∈ new)
  where

  data Result : Set where
    done   : (V : List Nat) →
             (∀ {v} → v ∈ V → Path g s v) →
             (∀ {u w} → u ∈ V → w ∈ g u → w ∈ V) →
             s ∈ V → Result
    gaveUp : Result

  loop : (fuel : Nat) (V F : List Nat) →
         (∀ {v} → v ∈ V → Path g s v) →
         (∀ {v} → v ∈ F → Path g s v) →
         (∀ {u w} → u ∈ V → w ∈ g u → w ∈ V ⊎ w ∈ F) →
         s ∈ V ⊎ s ∈ F → Result
  loop zero    V F       pv pf cl si = gaveUp
  loop (suc f) V []      pv pf cl si = done V pv cl' (only si)
    where
    only : ∀ {x} → x ∈ V ⊎ x ∈ [] → x ∈ V
    only (inj₁ m) = m
    only (inj₂ ())
    cl' : ∀ {u w} → u ∈ V → w ∈ g u → w ∈ V
    cl' u∈ w∈ = only (cl u∈ w∈)
  loop (suc f) V (u ∷ F) pv pf cl si with member? u V
  ... | yes u∈V = loop f V F pv (λ m → pf (there m)) (λ x∈ w∈ → drop (cl x∈ w∈)) (drop si)
    where
    -- u was visited already, so dropping it from the frontier loses nothing.
    drop : ∀ {x} → x ∈ V ⊎ x ∈ u ∷ F → x ∈ V ⊎ x ∈ F
    drop (inj₁ m)         = inj₁ m
    drop (inj₂ here)      = inj₁ u∈V
    drop (inj₂ (there m)) = inj₂ m
  ... | no _ = loop f (u ∷ V) (schedule F (g u)) pv' pf' cl' (move si)
    where
    pv' : ∀ {v} → v ∈ u ∷ V → Path g s v
    pv' here      = pf here
    pv' (there m) = pv m
    pf' : ∀ {v} → v ∈ schedule F (g u) → Path g s v
    pf' m with from F (g u) m
    ... | inj₁ n = pf (there n)
    ... | inj₂ n = snoc (pf here) n
    move : ∀ {x} → x ∈ V ⊎ x ∈ u ∷ F → x ∈ u ∷ V ⊎ x ∈ schedule F (g u)
    move (inj₁ m)         = inj₁ (there m)
    move (inj₂ here)      = inj₁ here
    move (inj₂ (there m)) = inj₂ (keep-old F (g u) m)
    cl' : ∀ {x w} → x ∈ u ∷ V → w ∈ g x → w ∈ u ∷ V ⊎ w ∈ schedule F (g u)
    cl' here      w∈ = inj₂ (keep-new F (g u) w∈)
    cl' (there m) w∈ = move (cl m w∈)

  search : Nat → Result
  search fuel = loop fuel [] (s ∷ []) (λ ()) (λ { here → [] ; (there ()) })
                     (λ ()) (inj₂ here)

  -- A completed search finds exactly the reachable vertices, whatever
  -- the fuel. Running out of fuel promises nothing.
  Exact : Result → Set
  Exact (done V _ _ _) = ∀ v → (v ∈ V → Path g s v) × (Path g s v → v ∈ V)
  Exact gaveUp         = ⊤

  exact : ∀ r → Exact r
  exact (done V pv cl si) v = pv , closed-reach cl si
  exact gaveUp              = tt

  -- The route to v that the evidence of a completed search records.
  routeTo : Nat → Result → Maybe (List Nat)
  routeTo v (done V pv _ _) with member? v V
  ... | yes m = just (route (pv m))
  ... | no _  = nothing
  routeTo v gaveUp = nothing

  visited : Result → Maybe (List Nat)
  visited (done V _ _ _) = just (reverse V [])
    where
    reverse : List Nat → List Nat → List Nat
    reverse []       acc = acc
    reverse (x ∷ xs) acc = reverse xs (x ∷ acc)
  visited gaveUp = nothing

-- The two disciplines, with their membership facts.

module BFS (g : Graph) (s : Nat) =
  Search g s (λ rest new → rest ++ new)
         (λ rest new m → ∈-++ˡ m) (λ rest new m → ∈-++ʳ rest m)
         (λ rest new m → ∈-split rest m)

swap : ∀ {A B : Set} → A ⊎ B → B ⊎ A
swap (inj₁ a) = inj₂ a
swap (inj₂ b) = inj₁ b

module DFS (g : Graph) (s : Nat) =
  Search g s (λ rest new → new ++ rest)
         (λ rest new m → ∈-++ʳ new m) (λ rest new m → ∈-++ˡ m)
         (λ rest new m → swap (∈-split new m))

------------------------------------------------------------------------
-- Computed

--   0 → 1, 2     1 → 3     2 → 3, 4     3 → 5     4 → 1     5 → 0
--   6 → 0, and 6 is not reachable from 0.
graph : Graph
graph 0 = 1 ∷ 2 ∷ []
graph 1 = 3 ∷ []
graph 2 = 3 ∷ 4 ∷ []
graph 3 = 5 ∷ []
graph 4 = 1 ∷ []
graph 5 = 0 ∷ []
graph 6 = 0 ∷ []
graph _ = []

bfs-order : BFS.visited graph 0 (BFS.search graph 0 50) ≡ just (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ [])
bfs-order = refl

dfs-order : DFS.visited graph 0 (DFS.search graph 0 50) ≡ just (0 ∷ 1 ∷ 3 ∷ 5 ∷ 2 ∷ 4 ∷ [])
dfs-order = refl

too-little-fuel : BFS.visited graph 0 (BFS.search graph 0 3) ≡ nothing
too-little-fuel = refl

-- The routes recorded by the evidence of each search.
bfs-route : BFS.routeTo graph 0 5 (BFS.search graph 0 50) ≡ just (0 ∷ 1 ∷ 3 ∷ 5 ∷ [])
bfs-route = refl

dfs-route : DFS.routeTo graph 0 4 (DFS.search graph 0 50) ≡ just (0 ∷ 2 ∷ 4 ∷ [])
dfs-route = refl

unreachable : BFS.routeTo graph 0 6 (BFS.search graph 0 50) ≡ nothing
unreachable = refl
