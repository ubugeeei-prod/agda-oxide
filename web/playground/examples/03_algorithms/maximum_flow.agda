module maximum_flow where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_; _*_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Maximum flow by the Edmonds–Karp method: repeatedly find a shortest
-- augmenting path in the residual network by breadth-first search and
-- push its bottleneck along it, forward where an edge has spare capacity
-- and backward, cancelling flow, where it has none.
--
-- A flow assigns each ordered pair of vertices a natural number. Proved,
-- for every network: augmenting along any path from the source to the
-- sink, whichever search found it, keeps every edge within its capacity
-- and keeps flow conservation at every vertex other than the source and
-- the sink, so the algorithm's result is a valid flow. The proof tracks
-- the one vertex whose balance is off by the amount pushed while the
-- path is walked. Computed: the value of the maximum flow of a sample
-- network, and a cut, the vertices the residual network still reaches
-- from the source, whose capacity equals that value. By the max-flow
-- min-cut theorem, which is not proved here, that certifies optimality.

infixr 2 _×_
infixr 6 _&&_
infix  4 _≤_ _<_
infix  3 ¬_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : ¬ P → Dec P

_&&_ : Bool → Bool → Bool
true  && b = b
false && b = false

&&-true : ∀ b → (b && true) ≡ b
&&-true true  = refl
&&-true false = refl

&&-false : ∀ b → (b && false) ≡ false
&&-false true  = refl
&&-false false = refl

------------------------------------------------------------------------
-- Arithmetic

+-zero : ∀ n → n + 0 ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-cancelʳ : ∀ a b c → a + c ≡ b + c → a ≡ b
+-cancelʳ a b zero    e = trans (sym (+-zero a)) (trans e (+-zero b))
+-cancelʳ a b (suc c) e =
  +-cancelʳ a b c (suc-inj (trans (sym (+-suc a c)) (trans e (+-suc b c))))
  where
  suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-inj refl = refl

-- (a + b) + (c + d) ≡ (a + c) + (b + d)
interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
interchange a b c d =
  trans (+-assoc a b (c + d))
  (trans (cong (a +_) (trans (sym (+-assoc b c d))
                      (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
         (sym (+-assoc a c (b + d))))

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

monus-le : ∀ m d → m - d ≤ m
monus-le m       zero    = ≤-refl
monus-le zero    (suc d) = z≤n
monus-le (suc m) (suc d) = ≤-step (monus-le m d)

monus-plus : ∀ {d m} → d ≤ m → (m - d) + d ≡ m
monus-plus {zero}  {m}     z≤n     = +-zero m
monus-plus {suc d} {suc m} (s≤s p) = trans (+-suc (m - d) d) (cong suc (monus-plus p))

suc-inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-inj refl = refl

nat-eq : (m n : Nat) → Dec (m ≡ n)
nat-eq zero    zero    = yes refl
nat-eq zero    (suc n) = no (λ ())
nat-eq (suc m) zero    = no (λ ())
nat-eq (suc m) (suc n) with nat-eq m n
... | yes p = yes (cong suc p)
... | no ¬p = no (λ q → ¬p (suc-inj q))

≤? : (m n : Nat) → Dec (m ≤ n)
≤? zero    n       = yes z≤n
≤? (suc m) zero    = no (λ ())
≤? (suc m) (suc n) with ≤? m n
... | yes p = yes (s≤s p)
... | no ¬p = no (λ { (s≤s q) → ¬p q })

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero    zero    p = refl
==-sound (suc m) (suc n) p = cong suc (==-sound m n p)
==-sound zero    (suc n) ()
==-sound (suc m) zero    ()

==-refl : ∀ n → (n == n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

==-false : ∀ m n → ¬ m ≡ n → (m == n) ≡ false
==-false zero    zero    ne = ⊥-elim (ne refl)
==-false zero    (suc n) ne = refl
==-false (suc m) zero    ne = refl
==-false (suc m) (suc n) ne = ==-false m n (λ e → ne (cong suc e))

irrefl : ∀ {m} → suc m ≤ m → ⊥
irrefl {suc m} (s≤s p) = irrefl p

lt-neq : ∀ {m n} → suc m ≤ n → ¬ m ≡ n
lt-neq p refl = irrefl p

lower : ∀ {m n} → suc m ≤ n → m ≤ n
lower (s≤s p) = ≤-step p

&&-split : ∀ p q → (p && q) ≡ true → (p ≡ true) × (q ≡ true)
&&-split true q e = refl , e

------------------------------------------------------------------------
-- Flows and their sums

Flow : Set
Flow = Nat → Nat → Nat

-- d where the test holds, nothing otherwise.
pick : Bool → Nat → Nat
pick true  d = d
pick false d = 0

plusIf minusIf : Bool → Nat → Nat → Nat
plusIf  true  d m = m + d
plusIf  false d m = m
minusIf true  d m = m - d
minusIf false d m = m

-- Add or remove d on the single entry (a, b).
add sub : Nat → Nat → Nat → Flow → Flow
add a b d f u v = plusIf  ((u == a) && (v == b)) d (f u v)
sub a b d f u v = minusIf ((u == a) && (v == b)) d (f u v)

module Network (n : Nat) (c : Flow) (s t : Nat) where

  -- Sums over the vertices 0 … k − 1.
  sum : Nat → (Nat → Nat) → Nat
  sum zero    g = 0
  sum (suc k) g = sum k g + g k

  out inn : Flow → Nat → Nat
  out f x = sum n (λ v → f x v)
  inn f x = sum n (λ v → f v x)

  sum-ext : ∀ k {g h : Nat → Nat} → (∀ v → g v ≡ h v) → sum k g ≡ sum k h
  sum-ext zero    e = refl
  sum-ext (suc k) e = cong₂ _+_ (sum-ext k e) (e k)

  sum-+ : ∀ k (g h : Nat → Nat) → sum k (λ v → g v + h v) ≡ sum k g + sum k h
  sum-+ zero    g h = refl
  sum-+ (suc k) g h =
    trans (cong (_+ (g k + h k)) (sum-+ k g h)) (interchange (sum k g) (sum k h) (g k) (h k))

  sum-zero : ∀ k → sum k (λ _ → 0) ≡ 0
  sum-zero zero    = refl
  sum-zero (suc k) = trans (+-zero _) (sum-zero k)

  sum-none : ∀ k b d → k ≤ b → sum k (λ v → pick (v == b) d) ≡ 0
  sum-none zero    b d _ = refl
  sum-none (suc k) b d k<b rewrite ==-false k b (lt-neq k<b) =
    trans (+-zero _) (sum-none k b d (lower k<b))

  sum-one : ∀ k b d → b < k → sum k (λ v → pick (v == b) d) ≡ d
  sum-one (suc k) b d (s≤s b≤k) with nat-eq b k
  ... | yes refl rewrite ==-refl b = cong (_+ d) (sum-none b b d ≤-refl)
  ... | no ne rewrite ==-false k b (λ e → ne (sym e)) =
    trans (+-zero _) (sum-one k b d (strict b≤k ne))
    where
    strict : ∀ {m n} → m ≤ n → ¬ m ≡ n → m < n
    strict {zero}  {zero}  z≤n     ne = ⊥-elim (ne refl)
    strict {zero}  {suc n} z≤n     ne = s≤s z≤n
    strict {suc m} {suc n} (s≤s p) ne = s≤s (strict p (λ e → ne (cong suc e)))

  -- Changing the entry (a, b) by d changes row a's sum by d.
  out-shift : ∀ (h : Nat → Nat) a b d x → b < n →
              sum n (λ v → h v + pick ((x == a) && (v == b)) d) ≡ sum n h + pick (x == a) d
  out-shift h a b d x b<n with x == a
  ... | true  = trans (sum-+ n h _) (cong (sum n h +_) (sum-one n b d b<n))
  ... | false = trans (sum-+ n h _) (cong (sum n h +_) (sum-zero n))

  -- ...and column b's sum by d.
  in-shift : ∀ (h : Nat → Nat) a b d x → a < n →
             sum n (λ v → h v + pick ((v == a) && (x == b)) d) ≡ sum n h + pick (x == b) d
  in-shift h a b d x a<n with x == b
  ... | true  =
    trans (sum-+ n h _)
          (cong (sum n h +_) (trans (sum-ext n (λ v → cong (λ p → pick p d) (&&-true (v == a))))
                                    (sum-one n a d a<n)))
  ... | false =
    trans (sum-+ n h _)
          (cong (sum n h +_) (trans (sum-ext n (λ v → cong (λ p → pick p d) (&&-false (v == a))))
                                    (sum-zero n)))

  plusIf-pick : ∀ p d m → plusIf p d m ≡ m + pick p d
  plusIf-pick true  d m = refl
  plusIf-pick false d m = sym (+-zero m)

  out-add : ∀ f a b d x → b < n → out (add a b d f) x ≡ out f x + pick (x == a) d
  out-add f a b d x b<n =
    trans (sum-ext n (λ v → plusIf-pick _ d (f x v))) (out-shift (λ v → f x v) a b d x b<n)

  in-add : ∀ f a b d x → a < n → inn (add a b d f) x ≡ inn f x + pick (x == b) d
  in-add f a b d x a<n =
    trans (sum-ext n (λ v → plusIf-pick _ d (f v x))) (in-shift (λ v → f v x) a b d x a<n)

  sub-pick-go : ∀ (f : Flow) a b d → d ≤ f a b → ∀ u v p → (u == a) && (v == b) ≡ p →
                f u v ≡ minusIf p d (f u v) + pick p d
  sub-pick-go f a b d d≤ u v true e with &&-split (u == a) (v == b) e
  ... | ea , eb with ==-sound u a ea | ==-sound v b eb
  ...   | refl | refl = sym (monus-plus d≤)
  sub-pick-go f a b d d≤ u v false e = sym (+-zero (f u v))

  -- Removing d from the entry (a, b), which holds at least d.
  sub-pick : ∀ (f : Flow) a b d → d ≤ f a b → ∀ u v →
             f u v ≡ sub a b d f u v + pick ((u == a) && (v == b)) d
  sub-pick f a b d d≤ u v = sub-pick-go f a b d d≤ u v _ refl

  out-sub : ∀ f a b d x → d ≤ f a b → b < n → out f x ≡ out (sub a b d f) x + pick (x == a) d
  out-sub f a b d x d≤ b<n =
    trans (sum-ext n (λ v → sub-pick f a b d d≤ x v))
          (out-shift (λ v → sub a b d f x v) a b d x b<n)

  in-sub : ∀ f a b d x → d ≤ f a b → a < n → inn f x ≡ inn (sub a b d f) x + pick (x == b) d
  in-sub f a b d x d≤ a<n =
    trans (sum-ext n (λ v → sub-pick f a b d d≤ v x))
          (in-shift (λ v → sub a b d f v x) a b d x a<n)

  ----------------------------------------------------------------------
  -- Valid flows

  Capacity : Flow → Set
  Capacity f = ∀ u v → f u v ≤ c u v

  Conserved : Flow → Set
  Conserved f = ∀ x → ¬ x ≡ s → ¬ x ≡ t → out f x ≡ inn f x

  add-capacity-go : ∀ (f : Flow) a b d → Capacity f → f a b + d ≤ c a b → ∀ u v p →
                    (u == a) && (v == b) ≡ p → plusIf p d (f u v) ≤ c u v
  add-capacity-go f a b d cap room u v true e with &&-split (u == a) (v == b) e
  ... | ea , eb with ==-sound u a ea | ==-sound v b eb
  ...   | refl | refl = room
  add-capacity-go f a b d cap room u v false e = cap u v

  add-capacity : ∀ f a b d → Capacity f → f a b + d ≤ c a b → Capacity (add a b d f)
  add-capacity f a b d cap room u v = add-capacity-go f a b d cap room u v _ refl

  sub-capacity : ∀ f a b d → Capacity f → Capacity (sub a b d f)
  sub-capacity f a b d cap u v = ≤-trans (minusIf-le ((u == a) && (v == b))) (cap u v)
    where
    minusIf-le : ∀ p → minusIf p d (f u v) ≤ f u v
    minusIf-le true  = monus-le (f u v) d
    minusIf-le false = ≤-refl

  -- While a path is walked, only its current end y is out of balance, by
  -- the d pushed into it.
  Balanced : Nat → Flow → Nat → Set
  Balanced d f y = ∀ x → ¬ x ≡ s → ¬ x ≡ t → out f x + pick (x == y) d ≡ inn f x

  balanced-start : ∀ d f → Conserved f → Balanced d f s
  balanced-start d f cons x ns nt rewrite ==-false x s ns = trans (+-zero _) (cons x ns nt)

  balanced-end : ∀ d f → Balanced d f t → Conserved f
  balanced-end d f bal x ns nt =
    trans (sym (+-zero (out f x)))
          (trans (cong (out f x +_) (sym (pick0 (==-false x t nt)))) (bal x ns nt))
    where
    pick0 : ∀ {p} → p ≡ false → pick p d ≡ 0
    pick0 refl = refl

  -- Push d forward along y → z.
  balanced-forward : ∀ d f y z → y < n → z < n → Balanced d f y → Balanced d (add y z d f) z
  balanced-forward d f y z y<n z<n bal x ns nt =
    trans (cong (_+ pick (x == z) d) (out-add f y z d x z<n))
    (trans (cong (_+ pick (x == z) d) (bal x ns nt))
           (sym (in-add f y z d x y<n)))

  -- Push d along y → z by cancelling d of the flow on z → y.
  balanced-backward : ∀ d f y z → y < n → z < n → d ≤ f z y →
                      Balanced d f y → Balanced d (sub z y d f) z
  balanced-backward d f y z y<n z<n d≤ bal x ns nt =
    +-cancelʳ _ _ (pick (x == y) d)
      (trans (sym (cong (_+ pick (x == y) d) (out-sub f z y d x d≤ y<n)))
             (trans (bal x ns nt) (in-sub f z y d x d≤ z<n)))

  ----------------------------------------------------------------------
  -- Augmenting paths

  -- Push d from y along the vertices of a path, which must end at t.
  -- Each step goes forward if the edge has room for d, else backward if
  -- the reverse edge carries d; otherwise the augmentation fails.
  augment : Flow → (y : Nat) → List Nat → Nat → Maybe Flow
  augment f y []         d with nat-eq y t
  ... | yes _ = just f
  ... | no _  = nothing
  augment f y (z ∷ rest) d with ≤? (suc y) n | ≤? (suc z) n
  ... | no _  | _     = nothing
  ... | yes _ | no _  = nothing
  ... | yes _ | yes _ with ≤? (f y z + d) (c y z)
  ...   | yes _ = augment (add y z d f) z rest d
  ...   | no _ with ≤? d (f z y)
  ...     | yes _ = augment (sub z y d f) z rest d
  ...     | no _  = nothing

  augment-valid : ∀ f y path d {f'} → Capacity f → Balanced d f y →
                  augment f y path d ≡ just f' → Capacity f' × Conserved f'
  augment-valid f y [] d cap bal e with nat-eq y t
  augment-valid f y [] d cap bal refl | yes refl = cap , balanced-end d f bal
  augment-valid f y [] d cap bal () | no _
  augment-valid f y (z ∷ rest) d cap bal e with ≤? (suc y) n | ≤? (suc z) n
  augment-valid f y (z ∷ rest) d cap bal () | no _  | _
  augment-valid f y (z ∷ rest) d cap bal () | yes _ | no _
  augment-valid f y (z ∷ rest) d cap bal e  | yes y<n | yes z<n with ≤? (f y z + d) (c y z)
  ... | yes room =
    augment-valid (add y z d f) z rest d (add-capacity f y z d cap room)
                  (balanced-forward d f y z y<n z<n bal) e
  ... | no _ with ≤? d (f z y)
  ...   | yes back =
    augment-valid (sub z y d f) z rest d (sub-capacity f z y d cap)
                  (balanced-backward d f y z y<n z<n back bal) e
  augment-valid f y (z ∷ rest) d cap bal () | yes y<n | yes z<n | no _ | no _

  ----------------------------------------------------------------------
  -- Edmonds–Karp

  min max : Nat → Nat → Nat
  min a b = choose (≤? a b)
    where
    choose : Dec (a ≤ b) → Nat
    choose (yes _) = a
    choose (no _)  = b
  max a b = choose (≤? a b)
    where
    choose : Dec (a ≤ b) → Nat
    choose (yes _) = b
    choose (no _)  = a

  -- What can still be pushed from u to v.
  residual : Flow → Nat → Nat → Nat
  residual f u v = max (c u v - f u v) (f v u)

  bottleneck : Flow → Nat → List Nat → Nat
  bottleneck f y []           = 0
  bottleneck f y (z ∷ [])     = residual f y z
  bottleneck f y (z ∷ w ∷ ps) = min (residual f y z) (bottleneck f z (w ∷ ps))

  vertices : Nat → List Nat
  vertices zero    = []
  vertices (suc k) = append (vertices k) k
    where
    append : List Nat → Nat → List Nat
    append []       y = y ∷ []
    append (x ∷ xs) y = x ∷ append xs y

  elem : Nat → List Nat → Bool
  elem x []       = false
  elem x (y ∷ ys) = orElse (x == y) (elem x ys)
    where
    orElse : Bool → Bool → Bool
    orElse true  _ = true
    orElse false b = b

  reverse : List Nat → List Nat → List Nat
  reverse []       acc = acc
  reverse (x ∷ xs) acc = reverse xs (x ∷ acc)

  _++_ : ∀ {A : Set} → List A → List A → List A
  []       ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  -- Unvisited vertices w that v can still push to, with their paths.
  expand : Flow → Nat → List Nat → List Nat → List Nat → List (Nat × List Nat)
  expand f v rp vis []       = []
  expand f v rp vis (w ∷ ws) = keep (≤? 1 (residual f v w)) (elem w vis)
    where
    rest = expand f v rp vis ws
    keep : Dec (1 ≤ residual f v w) → Bool → List (Nat × List Nat)
    keep (yes _) false = (w , w ∷ rp) ∷ rest
    keep _       _     = rest

  firsts : List (Nat × List Nat) → List Nat
  firsts []             = []
  firsts ((w , _) ∷ ps) = w ∷ firsts ps

  -- Breadth-first search for a shortest augmenting path: the vertices
  -- after s, ending at t.
  bfs : Nat → Flow → List (Nat × List Nat) → List Nat → Maybe (List Nat)
  bfs zero    f queue               vis = nothing
  bfs (suc k) f []                  vis = nothing
  bfs (suc k) f ((v , rp) ∷ queue) vis = found (nat-eq v t)
    where
    found : Dec (v ≡ t) → Maybe (List Nat)
    found (yes _) = just (reverse rp [])
    found (no _)  = bfs k f (queue ++ new) (firsts new ++ vis)
      where
      new = expand f v rp vis (vertices n)

  findPath : Flow → Maybe (List Nat)
  findPath f = bfs (suc n) f ((s , []) ∷ []) (s ∷ [])

  zero-flow : Flow
  zero-flow u v = 0

  step : Flow → Maybe (List Nat) → Maybe Flow
  step f nothing  = nothing
  step f (just p) = augment f s p (bottleneck f s p)

  maxflow : Nat → Flow → Flow
  resume  : Nat → Flow → Maybe Flow → Flow

  maxflow zero    f = f
  maxflow (suc k) f = resume k f (step f (findPath f))

  resume k f (just f') = maxflow k f'
  resume k f nothing   = f

  -- The result is a valid flow, whatever the paths and the fuel.
  maxflow-valid : ∀ k f → Capacity f → Conserved f →
                  Capacity (maxflow k f) × Conserved (maxflow k f)
  resume-valid  : ∀ k f mp r → step f mp ≡ r → Capacity f → Conserved f →
                  Capacity (resume k f r) × Conserved (resume k f r)

  maxflow-valid zero    f cap cons = cap , cons
  maxflow-valid (suc k) f cap cons = resume-valid k f (findPath f) _ refl cap cons

  resume-valid k f mp       nothing   e  cap cons = cap , cons
  resume-valid k f nothing  (just f') () cap cons
  resume-valid k f (just p) (just f') e  cap cons
    with augment-valid f s p (bottleneck f s p) cap (balanced-start _ f cons) e
  ... | cap' , cons' = maxflow-valid k f' cap' cons'

  zero-capacity : Capacity zero-flow
  zero-capacity u v = z≤n

  zero-conserved : Conserved zero-flow
  zero-conserved x _ _ = trans (sum-zero n) (sym (sum-zero n))

  edmondsKarp : Flow
  edmondsKarp = maxflow (n * n) zero-flow

  edmondsKarp-valid : Capacity edmondsKarp × Conserved edmondsKarp
  edmondsKarp-valid = maxflow-valid (n * n) zero-flow zero-capacity zero-conserved

  value : Flow → Nat
  value f = out f s - inn f s

  -- The vertices the residual network still reaches from s.
  reach : Nat → Flow → List Nat → List Nat → List Nat
  reach zero    f frontier       vis = vis
  reach (suc k) f []             vis = vis
  reach (suc k) f (v ∷ frontier) vis = reach k f (frontier ++ firsts new) (firsts new ++ vis)
    where
    new = expand f v [] vis (vertices n)

  cutCapacity : List Nat → Nat
  cutCapacity S = sum n (λ u → sum n (λ v → crossing (elem u S) (elem v S) (c u v)))
    where
    crossing : Bool → Bool → Nat → Nat
    crossing true false w = w
    crossing _    _     w = 0

------------------------------------------------------------------------
-- Computed

-- The network of Cormen et al., source 0 and sink 5.
capacity : Flow
capacity 0 1 = 16
capacity 0 2 = 13
capacity 1 2 = 10
capacity 2 1 = 4
capacity 1 3 = 12
capacity 3 2 = 9
capacity 2 4 = 14
capacity 4 3 = 7
capacity 3 5 = 20
capacity 4 5 = 4
capacity _ _ = 0

module Sample = Network 6 capacity 0 5

flow-value : Sample.value Sample.edmondsKarp ≡ 23
flow-value = refl

min-cut : Sample.cutCapacity (Sample.reach 6 Sample.edmondsKarp (0 ∷ []) (0 ∷ [])) ≡ 23
min-cut = refl
