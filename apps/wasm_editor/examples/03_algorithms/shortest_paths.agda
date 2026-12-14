module shortest_paths where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Single-source shortest paths by the Bellman–Ford algorithm on a
-- graph with natural-number edge weights. Each round relaxes every
-- edge: if going through u improves the estimate of v, v gets the
-- estimate of u plus the weight, together with the path that realises it.
--
-- Proved: every estimate is realised by a path of exactly that weight
-- (by construction: an estimate is a weight paired with its path); and
-- after k rounds the estimate of every vertex is at most the weight of
-- every path to it with at most k edges. With nonnegative weights a
-- shortest walk can be shortened to a simple path with fewer than n
-- edges, so n − 1 rounds give true distances; that cycle-removal step is
-- not proved here. Computed: the distances and routes of a sample graph.

infixr 2 _×_
infixr 1 _⊎_
infix  4 _≤_ _∈_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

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

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

+-monoˡ : ∀ {m n} w → m ≤ n → m + w ≤ n + w
+-monoˡ w z≤n     = plus w
  where
  plus : ∀ w {n} → w ≤ n + w
  plus w {zero}  = ≤-refl
  plus w {suc n} = ≤-step (plus w)
+-monoˡ w (s≤s p) = s≤s (+-monoˡ w p)

ltb : Nat → Nat → Bool
ltb m       zero    = false
ltb zero    (suc n) = true
ltb (suc m) (suc n) = ltb m n

ltb-true : ∀ m n → ltb m n ≡ true → m ≤ n
ltb-true m       zero    ()
ltb-true zero    (suc n) e = z≤n
ltb-true (suc m) (suc n) e = s≤s (ltb-true m n e)

ltb-false : ∀ m n → ltb m n ≡ false → n ≤ m
ltb-false m       zero    e = z≤n
ltb-false zero    (suc n) ()
ltb-false (suc m) (suc n) e = s≤s (ltb-false m n e)

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

------------------------------------------------------------------------
-- Weighted graphs and paths

-- An edge from u to v of weight w.
Edge : Set
Edge = Nat × Nat × Nat

-- The vertices vs index the table of estimates; the theorems assume that
-- the source and every edge's target are among them.
module BellmanFord (E : List Edge) (s : Nat) (vs : List Nat) where

  -- A path from s to v of total weight d, its last edge outermost.
  data WPath : Nat → Nat → Set where
    []   : WPath s 0
    step : ∀ {u v w d} → (u , v , w) ∈ E → WPath u d → WPath v (d + w)

  edges : ∀ {v d} → WPath v d → Nat
  edges []         = 0
  edges (step _ p) = suc (edges p)

  route : ∀ {v d} → WPath v d → List Nat
  route []                 = s ∷ []
  route (step {v = v} _ p) = append (route p) v
    where
    append : List Nat → Nat → List Nat
    append []       y = y ∷ []
    append (x ∷ xs) y = x ∷ append xs y

  -- An estimate: nothing yet, or a weight with a path realising it.
  Estimate : Nat → Set
  Estimate v = Maybe (Σ Nat (λ d → WPath v d))

  -- A table holds one estimate for each listed vertex. A round reads the
  -- table it is given, so each round's work is done once.
  data Table : List Nat → Set where
    []  : Table []
    _∷_ : ∀ {w ws} → Estimate w → Table ws → Table (w ∷ ws)

  get : ∀ {ws} → Table ws → (x : Nat) → Estimate x
  get []                  x = nothing
  get (_∷_ {w} e t) x with nat-eq x w
  ... | yes refl = e
  ... | no _     = get t x

  set : ∀ {ws} (v : Nat) → Estimate v → Table ws → Table ws
  set v e []                = []
  set v e (_∷_ {w} old t) with nat-eq v w
  ... | yes refl = e ∷ t
  ... | no _     = old ∷ set v e t

  get-set-same : ∀ {ws} v e (t : Table ws) → v ∈ ws → get (set v e t) v ≡ e
  get-set-same v e (_∷_ {w} old t) m with nat-eq v w
  get-set-same v e (_∷_ {w} old t) m | yes refl with nat-eq v v
  ... | yes refl = refl
  ... | no ne    = ⊥-elim (ne refl)
  get-set-same v e (_∷_ {w} old t) here      | no ne = ⊥-elim (ne refl)
  get-set-same v e (_∷_ {w} old t) (there m) | no ne with nat-eq v w
  ... | yes p = ⊥-elim (ne p)
  ... | no _  = get-set-same v e t m

  -- At v itself, setting either took effect or v is not in the table.
  get-set-at : ∀ {ws} v e (t : Table ws) → (get (set v e t) v ≡ e) ⊎ (get (set v e t) v ≡ get t v)
  get-set-at v e []                = inj₂ refl
  get-set-at v e (_∷_ {w} old t) with nat-eq v w
  get-set-at v e (_∷_ {w} old t) | yes refl with nat-eq v v
  ... | yes refl = inj₁ refl
  ... | no ne    = ⊥-elim (ne refl)
  get-set-at v e (_∷_ {w} old t) | no ne with nat-eq v w
  ... | yes p = ⊥-elim (ne p)
  ... | no _  = get-set-at v e t

  get-set-other : ∀ {ws} v e (t : Table ws) x → (x ≡ v → ⊥) → get (set v e t) x ≡ get t x
  get-set-other v e []                x ne = refl
  get-set-other v e (_∷_ {w} old t) x ne with nat-eq v w
  get-set-other v e (_∷_ {w} old t) x ne | yes refl with nat-eq x v
  ... | yes p = ⊥-elim (ne p)
  ... | no _  = refl
  get-set-other v e (_∷_ {w} old t) x ne | no _ with nat-eq x w
  ... | yes refl = refl
  ... | no _     = get-set-other v e t x ne

  -- The estimate is at most n.
  Le : ∀ {v} → Estimate v → Nat → Set
  Le nothing        n = ⊥
  Le (just (d , _)) n = d ≤ n

  le-mono : ∀ {v a b} (e : Estimate v) → Le e a → a ≤ b → Le e b
  le-mono nothing        () q
  le-mono (just (d , _)) p  q = ≤-trans p q

  le-by : ∀ {v n} {e e' : Estimate v} → e' ≡ e → Le e n → Le e' n
  le-by refl l = l

  improves : ∀ {v} → Nat → Estimate v → Bool
  improves a nothing        = true
  improves a (just (d , _)) = ltb a d

  improves-le : ∀ {v} a (e : Estimate v) n → improves a e ≡ true → Le e n → a ≤ n
  improves-le a nothing        n i ()
  improves-le a (just (d , _)) n i l = ≤-trans (ltb-true a d i) l

  kept-le : ∀ {v} a (e : Estimate v) → improves a e ≡ false → Le e a
  kept-le a nothing        ()
  kept-le a (just (d , _)) i = ltb-false a d i

  Est : Set
  Est = Table vs

  -- Relax one edge.
  relax : Est → (e : Edge) → e ∈ E → Est
  relax dist (u , v , w) m with get dist u
  ... | nothing = dist
  ... | just (du , pu) with improves (du + w) (get dist v)
  ...   | false = dist
  ...   | true  = set v (just (du + w , step m pu)) dist

  -- Relaxing never makes an estimate worse...
  relax-mono : ∀ dist e m x n → Le (get dist x) n → Le (get (relax dist e m) x) n
  relax-mono dist (u , v , w) m x n l with get dist u
  ... | nothing = l
  ... | just (du , pu) with improves (du + w) (get dist v) in i
  ...   | false = l
  ...   | true with nat-eq x v
  ...     | no ne = le-by (get-set-other v _ dist x ne) l
  ...     | yes refl with get-set-at x (just (du + w , step m pu)) dist
  ...       | inj₁ e = le-by e (improves-le (du + w) (get dist x) n i l)
  ...       | inj₂ e = le-by e l

  -- ...and after relaxing u → v, the estimate of v is at most that of u
  -- plus the weight.
  relax-edge : ∀ dist u v w (m : (u , v , w) ∈ E) n → v ∈ vs → Le (get dist u) n →
               Le (get (relax dist (u , v , w) m) v) (n + w)
  relax-edge dist u v w m n v∈ l with get dist u
  ... | nothing = ⊥-elim l
  ... | just (du , pu) with improves (du + w) (get dist v) in i
  ...   | false = le-mono (get dist v) (kept-le (du + w) (get dist v) i) (+-monoˡ w l)
  ...   | true  = le-by (get-set-same v _ dist v∈) (+-monoˡ w l)

  -- One round relaxes the edges of a sublist of E in order.
  relaxAll : (es : List Edge) → (∀ {e} → e ∈ es → e ∈ E) → Est → Est
  relaxAll []       sub dist = dist
  relaxAll (e ∷ es) sub dist = relaxAll es (λ m → sub (there m)) (relax dist e (sub here))

  relaxAll-mono : ∀ es (sub : ∀ {e} → e ∈ es → e ∈ E) dist x n →
                  Le (get dist x) n → Le (get (relaxAll es sub dist) x) n
  relaxAll-mono []       sub dist x n l = l
  relaxAll-mono (e ∷ es) sub dist x n l =
    relaxAll-mono es _ (relax dist e (sub here)) x n (relax-mono dist e (sub here) x n l)

  relaxAll-edge : ∀ es (sub : ∀ {e} → e ∈ es → e ∈ E) dist u v w n →
                  (u , v , w) ∈ es → v ∈ vs → Le (get dist u) n →
                  Le (get (relaxAll es sub dist) v) (n + w)
  relaxAll-edge (e ∷ es) sub dist u v w n here v∈ l =
    relaxAll-mono es _ (relax dist e (sub here)) v (n + w)
                  (relax-edge dist u v w (sub here) n v∈ l)
  relaxAll-edge (e ∷ es) sub dist u v w n (there m) v∈ l =
    relaxAll-edge es _ (relax dist e (sub here)) u v w n m v∈
                  (relax-mono dist e (sub here) u n l)

  round : Est → Est
  round dist = relaxAll E (λ m → m) dist

  initial : (ws : List Nat) → Table ws
  initial []       = []
  initial (w ∷ ws) with nat-eq s w
  ... | yes refl = just (0 , []) ∷ initial ws
  ... | no _     = nothing ∷ initial ws

  rounds : Nat → Est
  rounds zero    = initial vs
  rounds (suc k) = round (rounds k)

  initial-source : ∀ ws → s ∈ ws → Le (get (initial ws) s) 0
  initial-source (w ∷ ws) m with nat-eq s w
  initial-source (w ∷ ws) m | yes refl with nat-eq s s
  ... | yes refl = z≤n
  ... | no ne    = ⊥-elim (ne refl)
  initial-source (w ∷ ws) here      | no ne = ⊥-elim (ne refl)
  initial-source (w ∷ ws) (there m) | no ne with nat-eq s w
  ... | yes p = ⊥-elim (ne p)
  ... | no _  = initial-source ws m

  module _ (s∈ : s ∈ vs) (targets : ∀ {u v w} → (u , v , w) ∈ E → v ∈ vs) where

    rounds-source : ∀ k → Le (get (rounds k) s) 0
    rounds-source zero    = initial-source vs s∈
    rounds-source (suc k) = relaxAll-mono E _ (rounds k) s 0 (rounds-source k)

    -- After k rounds no path with at most k edges is shorter than the
    -- estimate.
    optimal : ∀ k {v d} (p : WPath v d) → edges p ≤ k → Le (get (rounds k) v) d
    optimal k       []                         _       = rounds-source k
    optimal (suc k) (step {u} {v} {w} {d} m p) (s≤s l) =
      relaxAll-edge E (λ m → m) (rounds k) u v w d m (targets m) (optimal k p l)

  weight : ∀ {v} → Estimate v → Maybe Nat
  weight nothing        = nothing
  weight (just (d , _)) = just d

  routeOf : ∀ {v} → Estimate v → Maybe (List Nat)
  routeOf nothing        = nothing
  routeOf (just (_ , p)) = just (route p)

------------------------------------------------------------------------
-- Computed

--   0 →(4) 1   0 →(1) 2   2 →(2) 1   1 →(1) 3   2 →(5) 3   3 →(3) 4
--   5 →(1) 0, and 5 is unreachable from 0.
sample : List Edge
sample = (0 , 1 , 4) ∷ (0 , 2 , 1) ∷ (2 , 1 , 2) ∷ (1 , 3 , 1) ∷
         (2 , 3 , 5) ∷ (3 , 4 , 3) ∷ (5 , 0 , 1) ∷ []

module Sample = BellmanFord sample 0 (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ [])

map : ∀ {A : Set} → (Nat → A) → List Nat → List A
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

-- Six vertices, five rounds.
dist-computed : map (λ v → Sample.weight (Sample.get (Sample.rounds 5) v)) (0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ []) ≡
                just 0 ∷ just 3 ∷ just 1 ∷ just 4 ∷ just 7 ∷ nothing ∷ []
dist-computed = refl

route-computed : Sample.routeOf (Sample.get (Sample.rounds 5) 4) ≡ just (0 ∷ 2 ∷ 1 ∷ 3 ∷ 4 ∷ [])
route-computed = refl

-- This edge order happens to settle vertex 4 within one round.
one-round : Sample.weight (Sample.get (Sample.rounds 1) 4) ≡ just 7
one-round = refl
