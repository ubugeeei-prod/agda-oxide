module knaster_tarski where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The Knaster–Tarski theorem, twice.
--
-- 1. On every finite lattice with decidable order, a monotone map f has
--    a least fixed point, the meet of all x with f x ≤ x. The theorem is
--    proved for every such lattice. For the lattice of subsets of a
--    four-element set, the fixed point is computed: the vertices
--    reachable from vertex 0 in a small graph.
-- 2. On the lattice of predicates A → Set, the meet of all small
--    prefixed points lives one universe up, in Set₁. Predicatively one
--    proves only that it is a prefixed point below every small one. For
--    operators given by a container (shapes and positions) the inductive
--    type μ is a least fixed point in Set, and μ and the Set₁ meet are
--    proved to contain each other, so the meet is a fixed point too.

data ⊥ : Set where

------------------------------------------------------------------------
-- Part 1: finite lattices

infix 4 _∈_

data _∈_ {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → x ∈ x ∷ xs
  there : ∀ {y xs} → x ∈ xs → x ∈ y ∷ xs

filter : ∀ {A : Set} → (A → Bool) → List A → List A
filter p []       = []
filter p (x ∷ xs) with p x
... | true  = x ∷ filter p xs
... | false = filter p xs

∈-filter : ∀ {A : Set} (p : A → Bool) {x : A} {xs} → p x ≡ true → x ∈ xs → x ∈ filter p xs
∈-filter p px here rewrite px = here
∈-filter p {x} {y ∷ xs} px (there e) with p y
... | true  = there (∈-filter p px e)
... | false = ∈-filter p px e

filter-∈ : ∀ {A : Set} (p : A → Bool) {x : A} xs → x ∈ filter p xs → (p x ≡ true)
filter-∈ p (y ∷ xs) e with p y in eq
filter-∈ p (y ∷ xs) here      | true = eq
filter-∈ p (y ∷ xs) (there e) | true = filter-∈ p xs e
filter-∈ p (y ∷ xs) e         | false = filter-∈ p xs e

-- A finite lattice: a decidable partial order with binary meets and a
-- top element, whose elements are all listed.
record FiniteLattice : Set₁ where
  infix 4 _≤_
  infixr 7 _∧_
  field
    Carrier   : Set
    leq       : Carrier → Carrier → Bool
  _≤_ : Carrier → Carrier → Set
  x ≤ y = leq x y ≡ true
  field
    ≤-refl    : ∀ {x} → x ≤ x
    ≤-trans   : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
    ≤-antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≡ y
    _∧_       : Carrier → Carrier → Carrier
    ∧-lowerˡ  : ∀ {x y} → x ∧ y ≤ x
    ∧-lowerʳ  : ∀ {x y} → x ∧ y ≤ y
    ∧-greatest : ∀ {x y z} → z ≤ x → z ≤ y → z ≤ x ∧ y
    top       : Carrier
    top-greatest : ∀ {x} → x ≤ top
    elements  : List Carrier
    complete  : ∀ x → x ∈ elements

module KnasterTarski (L : FiniteLattice) where
  open FiniteLattice L using (Carrier; leq; _≤_; ≤-refl; ≤-trans; ≤-antisym; _∧_;
                              ∧-lowerˡ; ∧-lowerʳ; ∧-greatest; top; top-greatest;
                              elements; complete)

  -- The meet of a list.
  ⋀ : List Carrier → Carrier
  ⋀ []       = top
  ⋀ (x ∷ xs) = x ∧ ⋀ xs

  ⋀-lower : ∀ {x xs} → x ∈ xs → ⋀ xs ≤ x
  ⋀-lower here      = ∧-lowerˡ
  ⋀-lower (there e) = ≤-trans ∧-lowerʳ (⋀-lower e)

  ⋀-greatest : ∀ {z} xs → (∀ {x} → x ∈ xs → z ≤ x) → z ≤ ⋀ xs
  ⋀-greatest []       below = top-greatest
  ⋀-greatest (x ∷ xs) below = ∧-greatest (below here) (⋀-greatest xs λ e → below (there e))

  Monotone : (Carrier → Carrier) → Set
  Monotone f = ∀ {x y} → x ≤ y → f x ≤ f y

  module _ (f : Carrier → Carrier) (mono : Monotone f) where
    -- The prefixed points of f, and their meet.
    prefixed : List Carrier
    prefixed = filter (λ x → leq (f x) x) elements

    lfp : Carrier
    lfp = ⋀ prefixed

    below-prefixed : ∀ {x} → f x ≤ x → lfp ≤ x
    below-prefixed p = ⋀-lower (∈-filter (λ x → leq (f x) x) p (complete _))

    -- f lfp is below every prefixed point x, since lfp ≤ x gives
    -- f lfp ≤ f x ≤ x, so it is below their meet.
    f-lfp≤lfp : f lfp ≤ lfp
    f-lfp≤lfp = ⋀-greatest prefixed λ {x} e →
      let fx≤x = filter-∈ (λ x → leq (f x) x) elements e
      in ≤-trans (mono (⋀-lower e)) fx≤x

    -- Then f lfp is itself prefixed, so lfp is below it.
    lfp≤f-lfp : lfp ≤ f lfp
    lfp≤f-lfp = below-prefixed (mono f-lfp≤lfp)

    fixed : f lfp ≡ lfp
    fixed = ≤-antisym f-lfp≤lfp lfp≤f-lfp

    least : ∀ {x} → f x ≡ x → lfp ≤ x
    least {x} p = below-prefixed (subst p)
      where
        subst : f x ≡ x → f x ≤ x
        subst q rewrite q = ≤-refl

    -- Kleene's iteration from the bottom, ⋀ elements, stays below lfp,
    -- by induction on the number of steps.
    iterate : Nat → Carrier
    iterate zero    = ⋀ elements
    iterate (suc n) = f (iterate n)

    iterate≤lfp : ∀ n → iterate n ≤ lfp
    iterate≤lfp zero    = ⋀-lower (complete lfp)
    iterate≤lfp (suc n) = ≤-trans (mono (iterate≤lfp n)) f-lfp≤lfp

-- Subsets of an n-element set as bit vectors, ordered by inclusion.

data Vec (A : Set) : Nat → Set where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

infixr 5 _∷_

_∧ᵇ_ : Bool → Bool → Bool
true  ∧ᵇ b = b
false ∧ᵇ b = false

_∨ᵇ_ : Bool → Bool → Bool
true  ∨ᵇ b = true
false ∨ᵇ b = b

implies : Bool → Bool → Bool
implies true  b = b
implies false b = true

⊆ᵇ : ∀ {n} → Vec Bool n → Vec Bool n → Bool
⊆ᵇ []       []       = true
⊆ᵇ (x ∷ xs) (y ∷ ys) = implies x y ∧ᵇ ⊆ᵇ xs ys

meet : ∀ {n} → Vec Bool n → Vec Bool n → Vec Bool n
meet []       []       = []
meet (x ∷ xs) (y ∷ ys) = (x ∧ᵇ y) ∷ meet xs ys

full : ∀ {n} → Vec Bool n
full {zero}  = []
full {suc n} = true ∷ full

∧ᵇ-split : ∀ {a b} → (a ∧ᵇ b) ≡ true → Σ (a ≡ true) (λ _ → b ≡ true)
∧ᵇ-split {true} {true} refl = refl , refl

∧ᵇ-intro : ∀ {a b} → a ≡ true → b ≡ true → (a ∧ᵇ b) ≡ true
∧ᵇ-intro refl refl = refl

implies-refl : ∀ a → implies a a ≡ true
implies-refl true  = refl
implies-refl false = refl

⊆-refl : ∀ {n} (xs : Vec Bool n) → ⊆ᵇ xs xs ≡ true
⊆-refl []       = refl
⊆-refl (x ∷ xs) = ∧ᵇ-intro (implies-refl x) (⊆-refl xs)

implies-trans : ∀ a b c → implies a b ≡ true → implies b c ≡ true → implies a c ≡ true
implies-trans true  true  c p q = q
implies-trans false b     c p q = refl

⊆-trans : ∀ {n} (xs ys zs : Vec Bool n) → ⊆ᵇ xs ys ≡ true → ⊆ᵇ ys zs ≡ true → ⊆ᵇ xs zs ≡ true
⊆-trans []       []       []       p q = refl
⊆-trans (x ∷ xs) (y ∷ ys) (z ∷ zs) p q with ∧ᵇ-split {implies x y} p | ∧ᵇ-split {implies y z} q
... | p₁ , p₂ | q₁ , q₂ = ∧ᵇ-intro (implies-trans x y z p₁ q₁) (⊆-trans xs ys zs p₂ q₂)

implies-antisym : ∀ a b → implies a b ≡ true → implies b a ≡ true → a ≡ b
implies-antisym true  true  p q = refl
implies-antisym false false p q = refl
implies-antisym true  false () q
implies-antisym false true  p ()

cons-≡ : ∀ {n} {x y : Bool} {xs ys : Vec Bool n} → x ≡ y → xs ≡ ys → (x ∷ xs) ≡ (y ∷ ys)
cons-≡ refl refl = refl

⊆-antisym : ∀ {n} (xs ys : Vec Bool n) → ⊆ᵇ xs ys ≡ true → ⊆ᵇ ys xs ≡ true → xs ≡ ys
⊆-antisym []       []       p q = refl
⊆-antisym (x ∷ xs) (y ∷ ys) p q with ∧ᵇ-split {implies x y} p | ∧ᵇ-split {implies y x} q
... | p₁ , p₂ | q₁ , q₂ = cons-≡ (implies-antisym x y p₁ q₁) (⊆-antisym xs ys p₂ q₂)

meet-lowerˡ : ∀ {n} (xs ys : Vec Bool n) → ⊆ᵇ (meet xs ys) xs ≡ true
meet-lowerˡ []       []       = refl
meet-lowerˡ (x ∷ xs) (y ∷ ys) = ∧ᵇ-intro (lemma x y) (meet-lowerˡ xs ys)
  where
    lemma : ∀ a b → implies (a ∧ᵇ b) a ≡ true
    lemma true  true  = refl
    lemma true  false = refl
    lemma false b     = refl

meet-lowerʳ : ∀ {n} (xs ys : Vec Bool n) → ⊆ᵇ (meet xs ys) ys ≡ true
meet-lowerʳ []       []       = refl
meet-lowerʳ (x ∷ xs) (y ∷ ys) = ∧ᵇ-intro (lemma x y) (meet-lowerʳ xs ys)
  where
    lemma : ∀ a b → implies (a ∧ᵇ b) b ≡ true
    lemma true  b = implies-refl b
    lemma false b = refl

meet-greatest : ∀ {n} (xs ys zs : Vec Bool n) → ⊆ᵇ zs xs ≡ true → ⊆ᵇ zs ys ≡ true →
                ⊆ᵇ zs (meet xs ys) ≡ true
meet-greatest []       []       []       p q = refl
meet-greatest (x ∷ xs) (y ∷ ys) (z ∷ zs) p q with ∧ᵇ-split {implies z x} p | ∧ᵇ-split {implies z y} q
... | p₁ , p₂ | q₁ , q₂ = ∧ᵇ-intro (lemma z x y p₁ q₁) (meet-greatest xs ys zs p₂ q₂)
  where
    lemma : ∀ c a b → implies c a ≡ true → implies c b ≡ true → implies c (a ∧ᵇ b) ≡ true
    lemma true  true  true  p q = refl
    lemma false a     b     p q = refl

full-greatest : ∀ {n} (xs : Vec Bool n) → ⊆ᵇ xs full ≡ true
full-greatest []       = refl
full-greatest (x ∷ xs) = ∧ᵇ-intro (lemma x) (full-greatest xs)
  where
    lemma : ∀ a → implies a true ≡ true
    lemma true  = refl
    lemma false = refl

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

subsets : ∀ n → List (Vec Bool n)
subsets zero    = [] ∷ []
subsets (suc n) = map (true ∷_) (subsets n) ++ map (false ∷_) (subsets n)

∈-map : ∀ {A B : Set} (f : A → B) {x xs} → x ∈ xs → f x ∈ map f xs
∈-map f here      = here
∈-map f (there e) = there (∈-map f e)

∈-++ˡ : ∀ {A : Set} {x : A} {xs} ys → x ∈ xs → x ∈ xs ++ ys
∈-++ˡ ys here      = here
∈-++ˡ ys (there e) = there (∈-++ˡ ys e)

∈-++ʳ : ∀ {A : Set} {x : A} xs {ys} → x ∈ ys → x ∈ xs ++ ys
∈-++ʳ []       e = e
∈-++ʳ (y ∷ xs) e = there (∈-++ʳ xs e)

subsets-complete : ∀ {n} (xs : Vec Bool n) → xs ∈ subsets n
subsets-complete []           = here
subsets-complete {suc n} (true  ∷ xs) = ∈-++ˡ (map (false ∷_) (subsets n)) (∈-map (true ∷_) (subsets-complete xs))
subsets-complete {suc n} (false ∷ xs) = ∈-++ʳ (map (true ∷_) (subsets n)) (∈-map (false ∷_) (subsets-complete xs))

Subsets : Nat → FiniteLattice
Subsets n = record
  { Carrier = Vec Bool n ; leq = ⊆ᵇ
  ; ≤-refl = λ {x} → ⊆-refl x
  ; ≤-trans = λ {x} {y} {z} → ⊆-trans x y z
  ; ≤-antisym = λ {x} {y} → ⊆-antisym x y
  ; _∧_ = meet
  ; ∧-lowerˡ = λ {x} {y} → meet-lowerˡ x y
  ; ∧-lowerʳ = λ {x} {y} → meet-lowerʳ x y
  ; ∧-greatest = λ {x} {y} {z} → meet-greatest x y z
  ; top = full ; top-greatest = λ {x} → full-greatest x
  ; elements = subsets n ; complete = subsets-complete }

-- A graph on the vertices 0–3 with the edges 0 → 1, 1 → 2 and 3 → 0.
-- One step from a set X of vertices adds vertex 0, the start, and the
-- successors of X. Its least fixed point is the set of vertices
-- reachable from 0.
step : Vec Bool 4 → Vec Bool 4
step (a ∷ b ∷ c ∷ d ∷ []) = true ∷ a ∷ b ∷ false ∷ []

step-monotone : ∀ {xs ys} → ⊆ᵇ xs ys ≡ true → ⊆ᵇ (step xs) (step ys) ≡ true
step-monotone {a ∷ b ∷ c ∷ d ∷ []} {a' ∷ b' ∷ c' ∷ d' ∷ []} p
  with ∧ᵇ-split {implies a a'} p
... | pa , p′ with ∧ᵇ-split {implies b b'} p′
...   | pb , _ = ∧ᵇ-intro refl (∧ᵇ-intro pa (∧ᵇ-intro pb refl))

open KnasterTarski (Subsets 4) using (lfp; iterate)

step-mono : ∀ {xs ys} → ⊆ᵇ xs ys ≡ true → ⊆ᵇ (step xs) (step ys) ≡ true
step-mono {xs} {ys} = step-monotone {xs} {ys}

reachable : lfp step (λ {x} {y} → step-mono {x} {y}) ≡ true ∷ true ∷ true ∷ false ∷ []
reachable = refl

-- Kleene's iteration reaches it after three steps.
kleene : iterate step (λ {x} {y} → step-mono {x} {y}) 3 ≡ true ∷ true ∷ true ∷ false ∷ []
kleene = refl

------------------------------------------------------------------------
-- Part 2: predicate lattices

Pred : ∀ ℓ → Set → Set (lsuc ℓ)
Pred ℓ A = A → Set ℓ

infix 4 _⊆_

_⊆_ : ∀ {ℓ ℓ′} {A : Set} → Pred ℓ A → Pred ℓ′ A → Set (ℓ ⊔ ℓ′)
P ⊆ Q = ∀ {x} → P x → Q x

module Impredicative {A : Set}
  (F : ∀ {ℓ} → Pred ℓ A → Pred ℓ A)
  (mono : ∀ {ℓ ℓ′} {P : Pred ℓ A} {Q : Pred ℓ′ A} → P ⊆ Q → F P ⊆ F Q) where

  -- The meet of all small prefixed points. It quantifies over every
  -- predicate in Set, so it lives in Set₁.
  ⋂ : Pred (lsuc lzero) A
  ⋂ x = ∀ (P : Pred lzero A) → F P ⊆ P → P x

  below-small : ∀ {P : Pred lzero A} → F P ⊆ P → ⋂ ⊆ P
  below-small {P} pre m = m P pre

  prefixed : F ⋂ ⊆ ⋂
  prefixed {x} f⋂ P pre = pre {x} (mono {P = ⋂} {Q = P} (λ {y} → below-small pre {y}) {x} f⋂)

  -- The converse ⋂ ⊆ F ⋂ would instantiate ⋂ at F ⋂, which is in Set₁,
  -- not Set. Without impredicativity it needs more about F, as below.

-- An operator given by a container: an element of F P at x is a shape
-- s at x with a P-element at each position, which points to another
-- element of A.
record Container (A : Set) : Set₁ where
  field
    Shape    : A → Set
    Position : ∀ x → Shape x → Set
    next     : ∀ x (s : Shape x) → Position x s → A

module Least {A : Set} (C : Container A) where
  open Container C using (Shape; Position; next)

  ⟦_⟧ : ∀ {ℓ} → Pred ℓ A → Pred ℓ A
  ⟦ P ⟧ x = Σ (Shape x) (λ s → ∀ p → P (next x s p))

  map⟦⟧ : ∀ {ℓ ℓ′} {P : Pred ℓ A} {Q : Pred ℓ′ A} → P ⊆ Q → ⟦ P ⟧ ⊆ ⟦ Q ⟧
  map⟦⟧ f {x} (s , ps) = s , λ p → f {next x s p} (ps p)

  -- The least fixed point as an inductive family.
  data μ (x : A) : Set where
    sup : (s : Shape x) → (∀ p → μ (next x s p)) → μ x

  roll : ⟦ μ ⟧ ⊆ μ
  roll (s , ps) = sup s ps

  unroll : μ ⊆ ⟦ μ ⟧
  unroll (sup s ps) = s , ps

  -- Induction: μ is below every prefixed point, at every level.
  induction : ∀ {ℓ} {P : Pred ℓ A} → ⟦ P ⟧ ⊆ P → μ ⊆ P
  induction pre {x} (sup s ps) = pre {x} (s , λ p → induction pre {next x s p} (ps p))

  open Impredicative (λ P → ⟦ P ⟧) map⟦⟧ using (⋂; below-small; prefixed)

  -- μ and the impredicative meet contain each other: μ is a small
  -- prefixed point, and the meet is prefixed.
  ⋂⊆μ : ⋂ ⊆ μ
  ⋂⊆μ {x} = below-small (λ {y} → roll {y}) {x}

  μ⊆⋂ : μ ⊆ ⋂
  μ⊆⋂ {x} = induction (λ {y} → prefixed {y}) {x}

  -- So the meet is a fixed point after all.
  postfixed : ⋂ ⊆ ⟦ ⋂ ⟧
  postfixed {x} m = map⟦⟧ (λ {y} → μ⊆⋂ {y}) {x} (unroll (⋂⊆μ {x} m))

-- The even numbers: 0 is even with no premises, and n + 2 is even when
-- n is. The number 1 has no shape.
evens : Container Nat
evens = record { Shape = Shape ; Position = Position ; next = next }
  where
    Shape : Nat → Set
    Shape zero          = ⊤
    Shape (suc zero)    = ⊥
    Shape (suc (suc n)) = ⊤

    Position : ∀ n → Shape n → Set
    Position zero          _ = ⊥
    Position (suc zero)    ()
    Position (suc (suc n)) _ = ⊤

    next : ∀ n (s : Shape n) → Position n s → Nat
    next zero          _ ()
    next (suc zero)    ()
    next (suc (suc n)) _ _ = n

open Least evens using (μ; sup; unroll)

even-4 : μ 4
even-4 = sup tt λ _ → sup tt λ _ → sup tt λ ()

not-even-3 : μ 3 → ⊥
not-even-3 (sup _ ps) with ps tt
... | sup () _
