module backtracking where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Backtracking explores partial solutions, extends each in every allowed
-- way, and abandons the ones that cannot be completed.
--
--   1. Subset sum: choose some elements of a list that add up to a target.
--      Each element is first tried in the solution; if no solution
--      follows, the search backtracks and leaves it out. The search is
--      proved sound and complete.
--   2. The n-queens puzzle: place queens on an n × n board, one per row,
--      so that no two attack each other. The search returns every
--      solution, and it is proved to return exactly the valid placements.

------------------------------------------------------------------------
-- Part 1. Subset sum

data ⊥ : Set where

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

sum : List Nat → Nat
sum []       = 0
sum (x ∷ xs) = x + sum xs

-- ys ⊆ xs: ys keeps some elements of xs, in order.
data _⊆_ : List Nat → List Nat → Set where
  []   : [] ⊆ []
  keep : ∀ {x xs ys} → ys ⊆ xs → (x ∷ ys) ⊆ (x ∷ xs)
  drop : ∀ {x xs ys} → ys ⊆ xs → ys ⊆ (x ∷ xs)

-- Does x fit into the target t, and what remains if it does?
data Fits (x t : Nat) : Set where
  fits : (r : Nat) → x + r ≡ t → Fits x t
  over : (∀ r → x + r ≡ t → ⊥) → Fits x t

suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
suc-injective refl = refl

fit : ∀ x t → Fits x t
fit zero    t       = fits t refl
fit (suc x) zero    = over (λ r ())
fit (suc x) (suc t) with fit x t
... | fits r p = fits r (cong suc p)
... | over q   = over (λ r p → q r (suc-injective p))

-- The search: try x, and backtrack to the rest when that fails.
search : List Nat → Nat → Maybe (List Nat)
search []       zero    = just []
search []       (suc t) = nothing
search (x ∷ xs) t with fit x t
... | over _   = search xs t
... | fits r _ with search xs r
...   | just ys = just (x ∷ ys)
...   | nothing = search xs t

-- P holds of the answer, if there is one.
Answer : (List Nat → Set) → Maybe (List Nat) → Set
Answer P (just ys) = P ys
Answer P nothing   = ⊤

Solves : List Nat → Nat → List Nat → Set
Solves xs t ys = (ys ⊆ xs) × (sum ys ≡ t)

-- Soundness: every returned list is a sublist with the target sum.
skip : ∀ {x xs t} m → Answer (Solves xs t) m → Answer (Solves (x ∷ xs) t) m
skip (just ys) (p , e) = drop p , e
skip nothing   _       = tt

sound : ∀ xs t → Answer (Solves xs t) (search xs t)
sound []       zero    = [] , refl
sound []       (suc t) = tt
sound (x ∷ xs) t with fit x t
... | over _   = skip (search xs t) (sound xs t)
... | fits r e with search xs r | sound xs r
...   | just ys | (p , s) = keep p , trans (cong (x +_) s) e
...   | nothing | _       = skip (search xs t) (sound xs t)

-- Completeness: if some sublist reaches the target, the search succeeds.
IsJust : Maybe (List Nat) → Set
IsJust (just _) = ⊤
IsJust nothing  = ⊥

+-cancelˡ : ∀ x {a b} → x + a ≡ x + b → a ≡ b
+-cancelˡ zero    e = e
+-cancelˡ (suc x) e = +-cancelˡ x (suc-injective e)

complete : ∀ {xs ys} t → ys ⊆ xs → sum ys ≡ t → IsJust (search xs t)
complete zero    []       e = tt
complete (suc t) []       ()
complete {x ∷ xs} t (drop p) e with fit x t
... | over _   = complete t p e
... | fits r _ with search xs r
...   | just _  = tt
...   | nothing = complete t p e
complete {x ∷ xs} {x ∷ ys} t (keep p) e with fit x t
... | over q   with q (sum ys) e
...   | ()
complete {x ∷ xs} {x ∷ ys} t (keep p) e | fits r f
  with search xs r | complete r p (+-cancelˡ x (trans e (sym f)))
...   | just _  | _  = tt
...   | nothing | ()

example : search (8 ∷ 6 ∷ 7 ∷ 5 ∷ 3 ∷ []) 16 ≡ just (8 ∷ 5 ∷ 3 ∷ [])
example = refl

------------------------------------------------------------------------
-- Part 2. The n-queens puzzle

-- Generic lists: membership, append, map, filter, and concatMap.
infix  4 _∈_
infixr 5 _++_

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

_++_ : {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

-- Keep x in front of ys exactly when the test passed.
keepIf : {A : Set} → Bool → A → List A → List A
keepIf true  x ys = x ∷ ys
keepIf false x ys = ys

filter : {A : Set} → (A → Bool) → List A → List A
filter p []       = []
filter p (x ∷ xs) = keepIf (p x) x (filter p xs)

concatMap : {A B : Set} → (A → List B) → List A → List B
concatMap f []       = []
concatMap f (x ∷ xs) = f x ++ concatMap f xs

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

∈-++ˡ : ∀ {A : Set} {x : A} {xs} ys → x ∈ xs → x ∈ xs ++ ys
∈-++ˡ ys here      = here
∈-++ˡ ys (there p) = there (∈-++ˡ ys p)

∈-++ʳ : ∀ {A : Set} {x : A} xs {ys} → x ∈ ys → x ∈ xs ++ ys
∈-++ʳ []       p = p
∈-++ʳ (_ ∷ xs) p = there (∈-++ʳ xs p)

∈-++⁻ : ∀ {A : Set} {x : A} xs {ys} → x ∈ xs ++ ys → (x ∈ xs) ⊎ (x ∈ ys)
∈-++⁻ []       p         = inj₂ p
∈-++⁻ (_ ∷ xs) here      = inj₁ here
∈-++⁻ (_ ∷ xs) (there p) with ∈-++⁻ xs p
... | inj₁ q = inj₁ (there q)
... | inj₂ q = inj₂ q

∈-map : ∀ {A B : Set} (f : A → B) {x xs} → x ∈ xs → f x ∈ map f xs
∈-map f here      = here
∈-map f (there p) = there (∈-map f p)

∈-map⁻ : ∀ {A B : Set} (f : A → B) {y} xs → y ∈ map f xs → Σ A (λ x → (x ∈ xs) × (y ≡ f x))
∈-map⁻ f (x ∷ xs) here      = x , here , refl
∈-map⁻ f (x ∷ xs) (there p) with ∈-map⁻ f xs p
... | z , q , e = z , there q , e

∈-filter : ∀ {A : Set} (p : A → Bool) {x} xs → x ∈ xs → p x ≡ true → x ∈ filter p xs
∈-filter p (x ∷ xs) here      e with p x
∈-filter p (x ∷ xs) here      refl | .true = here
∈-filter p (y ∷ xs) (there q) e with p y
... | true  = there (∈-filter p xs q e)
... | false = ∈-filter p xs q e

∈-filter⁻ : ∀ {A : Set} (p : A → Bool) {x} xs → x ∈ filter p xs → (x ∈ xs) × (p x ≡ true)
∈-filter⁻ p {x} (y ∷ xs) q = go (p y) refl q
  where
    go : ∀ b → p y ≡ b → x ∈ keepIf b y (filter p xs) → (x ∈ y ∷ xs) × (p x ≡ true)
    go true  e here      = here , e
    go true  e (there r) with ∈-filter⁻ p xs r
    ... | m , t = there m , t
    go false e r with ∈-filter⁻ p xs r
    ... | m , t = there m , t

∈-concatMap : ∀ {A B : Set} (f : A → List B) {x y xs} → x ∈ xs → y ∈ f x → y ∈ concatMap f xs
∈-concatMap f {xs = x ∷ xs} here      q = ∈-++ˡ (concatMap f xs) q
∈-concatMap f {xs = z ∷ xs} (there p) q = ∈-++ʳ (f z) (∈-concatMap f p q)

∈-concatMap⁻ : ∀ {A B : Set} (f : A → List B) {y} xs → y ∈ concatMap f xs → Σ A (λ x → (x ∈ xs) × (y ∈ f x))
∈-concatMap⁻ f (x ∷ xs) p with ∈-++⁻ (f x) p
... | inj₁ q = x , here , q
... | inj₂ q with ∈-concatMap⁻ f xs q
...   | z , m , r = z , there m , r

-- Booleans and their meaning.
not : Bool → Bool
not true  = false
not false = true

_∧_ : Bool → Bool → Bool
true  ∧ b = b
false ∧ b = false

∧-split : ∀ a {b} → (a ∧ b) ≡ true → (a ≡ true) × (b ≡ true)
∧-split true e = refl , e

∧-intro : ∀ {a b} → a ≡ true → b ≡ true → (a ∧ b) ≡ true
∧-intro refl e = e

¬_ : Set → Set
¬ A = A → ⊥

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero    zero    _ = refl
==-sound (suc m) (suc n) e = cong suc (==-sound m n e)
==-sound zero    (suc n) ()
==-sound (suc m) zero    ()

==-refl : ∀ n → (n == n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

false≢true : false ≡ true → ⊥
false≢true ()

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

-- Two numbers differ.
differ : Nat → Nat → Bool
differ m n = not (m == n)

differ-sound : ∀ m n → differ m n ≡ true → ¬ (m ≡ n)
differ-sound m .m e refl = false≢true (trans (cong not (sym (==-refl m))) e)

differ-complete : ∀ m n → ¬ (m ≡ n) → differ m n ≡ true
differ-complete m n ne = go (m == n) refl
  where
    go : ∀ b → (m == n) ≡ b → differ m n ≡ true
    go true  e = ⊥-elim (ne (==-sound m n e))
    go false e = cong not e

-- The board. Rows are filled from the top; a placement lists the column
-- of each queen, the most recent row first.
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

-- The columns 0 … n - 1, last first.
range : Nat → List Nat
range zero    = []
range (suc n) = n ∷ range n

≤-split : ∀ {q n} → q ≤ n → (q ≡ n) ⊎ (q < n)
≤-split {n = zero}  z≤n     = inj₁ refl
≤-split {n = suc n} z≤n     = inj₂ (s≤s z≤n)
≤-split             (s≤s p) with ≤-split p
... | inj₁ e = inj₁ (cong suc e)
... | inj₂ l = inj₂ (s≤s l)

∈-range : ∀ {q} n → q < n → q ∈ range n
∈-range (suc n) (s≤s p) with ≤-split p
... | inj₁ refl = here
... | inj₂ l    = there (∈-range n l)

∈-range⁻ : ∀ {q} n → q ∈ range n → q < n
∈-range⁻ (suc n) here      = ≤-refl
∈-range⁻ (suc n) (there m) = ≤-step (∈-range⁻ n m)

-- A queen in column q and one d rows below it in column c do not attack
-- each other: different columns and different diagonals.
record Clear (q c d : Nat) : Set where
  field
    column  : ¬ (q ≡ c)
    rising  : ¬ (q ≡ c + d)
    falling : ¬ (c ≡ q + d)

-- A new queen in column q is safe from every queen already placed.
data Safe (q : Nat) : Nat → List Nat → Set where
  []  : ∀ {d} → Safe q d []
  _∷_ : ∀ {d c cs} → Clear q c d → Safe q (suc d) cs → Safe q d (c ∷ cs)

-- A valid placement: every column is on the board and every queen is
-- safe from the ones above it.
data Valid (n : Nat) : List Nat → Set where
  []    : Valid n []
  place : ∀ {q qs} → q < n → Safe q 1 qs → Valid n qs → Valid n (q ∷ qs)

-- The test the search runs, proved equivalent to Safe.
clear : Nat → Nat → Nat → Bool
clear q c d = differ q c ∧ (differ q (c + d) ∧ differ c (q + d))

safe : Nat → Nat → List Nat → Bool
safe q d []       = true
safe q d (c ∷ cs) = clear q c d ∧ safe q (suc d) cs

clear-sound : ∀ q c d → clear q c d ≡ true → Clear q c d
clear-sound q c d e with ∧-split (differ q c) e
... | e₁ , r with ∧-split (differ q (c + d)) r
...   | e₂ , e₃ = record
  { column  = differ-sound q c e₁
  ; rising  = differ-sound q (c + d) e₂
  ; falling = differ-sound c (q + d) e₃
  }

clear-complete : ∀ {q c d} → Clear q c d → clear q c d ≡ true
clear-complete {q} {c} {d} k =
  ∧-intro (differ-complete q c (Clear.column k))
    (∧-intro (differ-complete q (c + d) (Clear.rising k))
             (differ-complete c (q + d) (Clear.falling k)))

safe-sound : ∀ q d cs → safe q d cs ≡ true → Safe q d cs
safe-sound q d []       _ = []
safe-sound q d (c ∷ cs) e with ∧-split (clear q c d) e
... | e₁ , e₂ = clear-sound q c d e₁ ∷ safe-sound q (suc d) cs e₂

safe-complete : ∀ {q d cs} → Safe q d cs → safe q d cs ≡ true
safe-complete []       = refl
safe-complete (k ∷ ks) = ∧-intro (clear-complete k) (safe-complete ks)

-- The search. Each placement of k rows is extended by every safe column;
-- a placement with no safe column yields nothing, which is where the
-- search backtracks.
extend : Nat → List Nat → List (List Nat)
extend n qs = map (_∷ qs) (filter (λ q → safe q 1 qs) (range n))

queens : Nat → Nat → List (List Nat)
queens n zero    = [] ∷ []
queens n (suc k) = concatMap (extend n) (queens n k)

rows : List Nat → Nat
rows []       = 0
rows (_ ∷ qs) = suc (rows qs)

-- Soundness: every placement found is valid and fills k rows.
queens-sound : ∀ n k qs → qs ∈ queens n k → Valid n qs × (rows qs ≡ k)
queens-sound n zero    .[] here       = [] , refl
queens-sound n zero    qs  (there ())
queens-sound n (suc k) qs  m with ∈-concatMap⁻ (extend n) (queens n k) m
... | ps , pm , qm with ∈-map⁻ (_∷ ps) (filter (λ q → safe q 1 ps) (range n)) qm
...   | q , fm , refl with ∈-filter⁻ (λ q → safe q 1 ps) (range n) fm
...     | rm , st with queens-sound n k ps pm
...       | v , l = place (∈-range⁻ n rm) (safe-sound q 1 ps st) v , cong suc l

-- Completeness: every valid placement is found.
queens-complete : ∀ n qs → Valid n qs → qs ∈ queens n (rows qs)
queens-complete n []       []              = here
queens-complete n (q ∷ qs) (place q<n s v) =
  ∈-concatMap (extend n) (queens-complete n qs v)
    (∈-map (_∷ qs) (∈-filter (λ q → safe q 1 qs) (range n) (∈-range n q<n) (safe-complete s)))

-- The two solutions on a 4 × 4 board.
four : queens 4 4 ≡ (1 ∷ 3 ∷ 0 ∷ 2 ∷ []) ∷ (2 ∷ 0 ∷ 3 ∷ 1 ∷ []) ∷ []
four = refl
