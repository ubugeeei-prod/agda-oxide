module assignment_problem where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The assignment problem: n workers, n jobs and a cost for each pair;
-- give every worker a different job so that the total cost is least.
-- An assignment is a permutation σ of 0, …, n - 1, worker i doing job
-- σ i. The solver enumerates every permutation and keeps the cheapest.
-- Proved: the enumeration contains exactly the permutations, so the
-- answer is a permutation and costs no more than any permutation. The
-- search takes n! steps; the Hungarian algorithm, which solves the
-- problem in polynomial time, is not implemented here.

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

infix 4 _≤_ _∈_ _↭_
infix 3 ¬_
infixr 5 _++_

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

------------------------------------------------------------------------
-- Order on the naturals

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

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

-- The order is total.
≰→≥ : ∀ m n → ¬ m ≤ n → n ≤ m
≰→≥ zero    n       ¬p = ⊥-elim (¬p z≤n)
≰→≥ (suc m) zero    ¬p = z≤n
≰→≥ (suc m) (suc n) ¬p = s≤s (≰→≥ m n (λ p → ¬p (s≤s p)))

------------------------------------------------------------------------
-- Permutations and their enumeration

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

-- `Insert x ys zs`: zs is ys with x inserted somewhere.
data Insert {A : Set} (x : A) : List A → List A → Set where
  here  : ∀ {ys} → Insert x ys (x ∷ ys)
  there : ∀ {y ys zs} → Insert x ys zs → Insert x (y ∷ ys) (y ∷ zs)

-- A permutation inserts the first element into a permutation of the rest.
data _↭_ {A : Set} : List A → List A → Set where
  []  : [] ↭ []
  _∷_ : ∀ {x xs ys zs} → Insert x ys zs → xs ↭ ys → x ∷ xs ↭ zs

↭-refl : ∀ {A : Set} (xs : List A) → xs ↭ xs
↭-refl []       = []
↭-refl (x ∷ xs) = here ∷ ↭-refl xs

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

concatMap : ∀ {A B : Set} → (A → List B) → List A → List B
concatMap f []       = []
concatMap f (x ∷ xs) = f x ++ concatMap f xs

-- Every way of inserting x into ys.
insertions : ∀ {A : Set} → A → List A → List (List A)
insertions x []       = (x ∷ []) ∷ []
insertions x (y ∷ ys) = (x ∷ y ∷ ys) ∷ map (y ∷_) (insertions x ys)

perms : ∀ {A : Set} → List A → List (List A)
perms []       = [] ∷ []
perms (x ∷ xs) = concatMap (insertions x) (perms xs)

-- Membership in maps and concatenations, in both directions.
∈-map : ∀ {A B : Set} (f : A → B) {x xs} → x ∈ xs → f x ∈ map f xs
∈-map f here      = here
∈-map f (there i) = there (∈-map f i)

record Preimage {A B : Set} (f : A → B) (xs : List A) (y : B) : Set where
  constructor preimage
  field
    x     : A
    elem  : x ∈ xs
    image : f x ≡ y

∈-map⁻ : ∀ {A B : Set} (f : A → B) xs {y} → y ∈ map f xs → Preimage f xs y
∈-map⁻ f (x ∷ xs) here = preimage x here refl
∈-map⁻ f (x ∷ xs) (there i) with ∈-map⁻ f xs i
... | preimage x′ e p = preimage x′ (there e) p

∈-++ˡ : ∀ {A : Set} {y : A} {xs} ys → y ∈ xs → y ∈ xs ++ ys
∈-++ˡ ys here      = here
∈-++ˡ ys (there i) = there (∈-++ˡ ys i)

∈-++ʳ : ∀ {A : Set} {y : A} xs {ys} → y ∈ ys → y ∈ xs ++ ys
∈-++ʳ []       i = i
∈-++ʳ (x ∷ xs) i = there (∈-++ʳ xs i)

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

∈-++⁻ : ∀ {A : Set} {y : A} xs {ys} → y ∈ xs ++ ys → (y ∈ xs) ⊎ (y ∈ ys)
∈-++⁻ []       i         = inj₂ i
∈-++⁻ (x ∷ xs) here      = inj₁ here
∈-++⁻ (x ∷ xs) (there i) with ∈-++⁻ xs i
... | inj₁ j = inj₁ (there j)
... | inj₂ j = inj₂ j

∈-concatMap : ∀ {A B : Set} (f : A → List B) {x xs y} → x ∈ xs → y ∈ f x → y ∈ concatMap f xs
∈-concatMap f {xs = x ∷ xs}  here      j = ∈-++ˡ (concatMap f xs) j
∈-concatMap f {xs = x′ ∷ xs} (there i) j = ∈-++ʳ (f x′) (∈-concatMap f i j)

record Source {A B : Set} (f : A → List B) (xs : List A) (y : B) : Set where
  constructor source
  field
    x    : A
    elem : x ∈ xs
    from : y ∈ f x

∈-concatMap⁻ : ∀ {A B : Set} (f : A → List B) xs {y} → y ∈ concatMap f xs → Source f xs y
∈-concatMap⁻ f (x ∷ xs) i with ∈-++⁻ (f x) i
... | inj₁ j = source x here j
... | inj₂ j with ∈-concatMap⁻ f xs j
...   | source x′ e k = source x′ (there e) k

insertions-complete : ∀ {A : Set} {x : A} {ys zs} → Insert x ys zs → zs ∈ insertions x ys
insertions-complete {ys = []}     here      = here
insertions-complete {ys = y ∷ ys} here      = here
insertions-complete {ys = y ∷ ys} (there i) = there (∈-map (y ∷_) (insertions-complete i))

insertions-sound : ∀ {A : Set} (x : A) ys {zs} → zs ∈ insertions x ys → Insert x ys zs
insertions-sound x []       here      = here
insertions-sound x []       (there ())
insertions-sound x (y ∷ ys) here      = here
insertions-sound x (y ∷ ys) (there i) with ∈-map⁻ (y ∷_) (insertions x ys) i
... | preimage zs e refl = there (insertions-sound x ys e)

-- The enumeration holds every permutation of xs and nothing else.
perms-complete : ∀ {A : Set} {xs zs : List A} → xs ↭ zs → zs ∈ perms xs
perms-complete []      = here
perms-complete (i ∷ p) = ∈-concatMap (insertions _) (perms-complete p) (insertions-complete i)

perms-sound : ∀ {A : Set} (xs : List A) {zs} → zs ∈ perms xs → xs ↭ zs
perms-sound []       here       = []
perms-sound []       (there ())
perms-sound (x ∷ xs) i with ∈-concatMap⁻ (insertions x) (perms xs) i
... | source ys e j = insertions-sound x ys j ∷ perms-sound xs e

------------------------------------------------------------------------
-- Costs and the cheapest assignment

index : List Nat → Nat → Nat
index []       j       = 0
index (c ∷ cs) zero    = c
index (c ∷ cs) (suc j) = index cs j

-- Row i of the matrix holds the costs of worker i for each job.
cost : List (List Nat) → List Nat → Nat
cost []      σ       = 0
cost (r ∷ M) []      = 0
cost (r ∷ M) (j ∷ σ) = index r j + cost M σ

-- The cheaper of x and b, x on ties.
better : ∀ {A : Set} → (A → Nat) → A → A → A
better f x b with f x ≤? f b
... | yes _ = x
... | no  _ = b

-- The cheapest of x ∷ xs, the first one on ties. The recursive result is
-- passed to `better` once, so it is computed once.
argmin : ∀ {A : Set} → (A → Nat) → A → List A → A
argmin f x []       = x
argmin f x (y ∷ ys) = better f x (argmin f y ys)

better-∈ : ∀ {A : Set} (f : A → Nat) x b {xs} → b ∈ xs → better f x b ∈ x ∷ xs
better-∈ f x b i with f x ≤? f b
... | yes _ = here
... | no  _ = there i

argmin-∈ : ∀ {A : Set} (f : A → Nat) x xs → argmin f x xs ∈ x ∷ xs
argmin-∈ f x []       = here
argmin-∈ f x (y ∷ ys) = better-∈ f x (argmin f y ys) (argmin-∈ f y ys)

better-≤ˡ : ∀ {A : Set} (f : A → Nat) x b → f (better f x b) ≤ f x
better-≤ˡ f x b with f x ≤? f b
... | yes _ = ≤-refl
... | no ¬p = ≰→≥ _ _ ¬p

better-≤ʳ : ∀ {A : Set} (f : A → Nat) x b → f (better f x b) ≤ f b
better-≤ʳ f x b with f x ≤? f b
... | yes p = p
... | no  _ = ≤-refl

argmin-≤ : ∀ {A : Set} (f : A → Nat) x xs {z} → z ∈ x ∷ xs → f (argmin f x xs) ≤ f z
argmin-≤ f x []       here       = ≤-refl
argmin-≤ f x []       (there ())
argmin-≤ f x (y ∷ ys) here       = better-≤ˡ f x (argmin f y ys)
argmin-≤ f x (y ∷ ys) (there i)  =
  ≤-trans (better-≤ʳ f x (argmin f y ys)) (argmin-≤ f y ys i)

range : Nat → List Nat
range n = go 0 n
  where
  go : Nat → Nat → List Nat
  go i zero    = []
  go i (suc k) = i ∷ go (suc i) k

-- Search the identity and every permutation of 0, …, n - 1.
assign : List (List Nat) → Nat → List Nat
assign M n = argmin (cost M) (range n) (perms (range n))

candidate-perm : ∀ n {σ} → σ ∈ range n ∷ perms (range n) → range n ↭ σ
candidate-perm n here      = ↭-refl (range n)
candidate-perm n (there i) = perms-sound (range n) i

-- The answer is a permutation of the jobs ...
assign-perm : ∀ M n → range n ↭ assign M n
assign-perm M n = candidate-perm n (argmin-∈ (cost M) (range n) (perms (range n)))

-- ... and no permutation costs less.
assign-optimal : ∀ M n σ → range n ↭ σ → cost M (assign M n) ≤ cost M σ
assign-optimal M n σ p = argmin-≤ (cost M) (range n) (perms (range n)) (there (perms-complete p))

------------------------------------------------------------------------
-- Examples

-- Four workers and four jobs.
costs : List (List Nat)
costs = (9 ∷ 2 ∷ 7 ∷ 8 ∷ [])
      ∷ (6 ∷ 4 ∷ 3 ∷ 7 ∷ [])
      ∷ (5 ∷ 8 ∷ 1 ∷ 8 ∷ [])
      ∷ (7 ∷ 6 ∷ 9 ∷ 4 ∷ [])
      ∷ []

-- Worker 0 takes job 1, worker 1 job 0, worker 2 job 2, worker 3 job 3.
best : assign costs 4 ≡ 1 ∷ 0 ∷ 2 ∷ 3 ∷ []
best = refl

thirteen : cost costs (assign costs 4) ≡ 13
thirteen = refl

-- So every assignment costs at least 13.
at-least-13 : ∀ σ → range 4 ↭ σ → 13 ≤ cost costs σ
at-least-13 σ p = assign-optimal costs 4 σ p

-- There are 4! = 24 candidates.
length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

twenty-four : length (perms (range 4)) ≡ 24
twenty-four = refl
