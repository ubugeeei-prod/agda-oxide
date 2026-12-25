{-# OPTIONS --safe --without-K #-}

module unify_injectivity where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- Solving `f ?x ≟ v` by inverting the clauses of f. Each clause records
-- the head its body always has, or `nothing` for an unknown head. The
-- candidates for a head h are the clauses with head h and the clauses
-- with an unknown head. Agda 2.8.0 reports an error for no candidate,
-- commits to a single candidate, and postpones otherwise.
module Injectivity where
  data Empty : Set where

  data Dec (P : Set) : Set where
    yes : P → Dec P
    no : (P → Empty) → Dec P

  data _⊎_ (A B : Set) : Set where
    inl : A → A ⊎ B
    inr : B → A ⊎ B

  record Clause (A V H : Set) : Set where
    field
      matches : A → Bool
      body : A → V
      known : Maybe H

  open Clause public using (matches; body; known)

  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  data All {C : Set} (P : C → Set) : List C → Set where
    [] : All P []
    _∷_ : ∀ {c cs} → P c → All P cs → All P (c ∷ cs)

  data _∈_ (i : ℕ) : List ℕ → Set where
    here : ∀ {is} → i ∈ (i ∷ is)
    there : ∀ {j is} → i ∈ is → i ∈ (j ∷ is)

  shift : List ℕ → List ℕ
  shift [] = []
  shift (i ∷ is) = suc i ∷ shift is

  shift-∈ : ∀ {i is} → i ∈ is → suc i ∈ shift is
  shift-∈ here = here
  shift-∈ (there p) = there (shift-∈ p)

  module Inversion {A V H : Set} (head : V → H) (decide : (x y : H) → Dec (x ≡ y)) where
    -- The recorded head is the head of every result of the clause.
    Valid : Clause A V H → Set
    Valid c = ∀ {h} x → matches c x ≡ true → known c ≡ just h → head (body c x) ≡ h

    -- Clause i is the first clause that matches x, and returns v.
    data Fires : List (Clause A V H) → A → ℕ → V → Set where
      here : ∀ {c cs x v} → matches c x ≡ true → body c x ≡ v → Fires (c ∷ cs) x zero v
      there : ∀ {c cs x i v} → matches c x ≡ false → Fires cs x i v → Fires (c ∷ cs) x (suc i) v

    step : Maybe H → H → List ℕ → List ℕ
    step nothing h rest = zero ∷ shift rest
    step (just k) h rest with decide k h
    ... | yes _ = zero ∷ shift rest
    ... | no _ = shift rest

    candidates : H → List (Clause A V H) → List ℕ
    candidates h [] = []
    candidates h (c ∷ cs) = step (known c) h (candidates h cs)

    absurd : ∀ {B : Set} → Empty → B
    absurd ()

    flip : ∀ {B : Set} {x y : B} → x ≡ y → y ≡ x
    flip refl = refl

    -- A clause whose result has head h is a candidate for h.
    step-fired : ∀ m {h rest} → (∀ {k} → m ≡ just k → h ≡ k) → zero ∈ step m h rest
    step-fired nothing _ = here
    step-fired (just k) {h} same with decide k h
    ... | yes _ = here
    ... | no different = absurd (different (flip (same refl)))

    step-later : ∀ m {h i rest} → i ∈ rest → suc i ∈ step m h rest
    step-later nothing p = there (shift-∈ p)
    step-later (just k) {h} p with decide k h
    ... | yes _ = there (shift-∈ p)
    ... | no _ = shift-∈ p

    -- The clause that fires is a candidate for the head of its result.
    fired-candidate : ∀ {cs x i v} → All Valid cs → Fires cs x i v → i ∈ candidates (head v) cs
    fired-candidate {c ∷ _} {x} (valid ∷ _) (here m refl) = step-fired (known c) (valid x m)
    fired-candidate {c ∷ _} (_ ∷ valid) (there _ f) = step-later (known c) (fired-candidate valid f)

    -- No candidate: the equation has no solution, so an error is sound.
    none : ∀ {cs x i v} → All Valid cs → candidates (head v) cs ≡ [] → Fires cs x i v → Empty
    none valid empty f = absent empty (fired-candidate valid f)
      where
        absent : ∀ {is i} → is ≡ [] → i ∈ is → Empty
        absent refl ()

    -- One candidate: every solution fires it, so committing loses nothing.
    commit : ∀ {cs x i j v} → All Valid cs → candidates (head v) cs ≡ j ∷ [] → Fires cs x i v → i ≡ j
    commit valid single f = only single (fired-candidate valid f)
      where
        only : ∀ {is i j} → is ≡ j ∷ [] → i ∈ is → i ≡ j
        only refl here = refl
        only refl (there ())

    -- Distinct recorded heads: every clause has a known head that no
    -- later clause shares.
    Avoids : H → Clause A V H → Set
    Avoids h c = Σ H (λ k → Σ (known c ≡ just k) (λ _ → k ≡ h → Empty))

    data Distinct : List (Clause A V H) → Set where
      [] : Distinct []
      cons : ∀ {c cs k} → known c ≡ just k → All (Avoids k) cs → Distinct cs → Distinct (c ∷ cs)

    shift-[] : ∀ {is} → is ≡ [] → shift is ≡ []
    shift-[] refl = refl

    avoided : ∀ {h cs} → All (Avoids h) cs → candidates h cs ≡ []
    avoided [] = refl
    avoided {h} {c ∷ cs} ((k , recorded , different) ∷ rest) = go (known c) recorded
      where
        go : ∀ m → m ≡ just k → step m h (candidates h cs) ≡ []
        go (just .k) refl with decide k h
        ... | yes same = absurd (different same)
        ... | no _ = shift-[] (avoided rest)

    At-most-one : List ℕ → Set
    At-most-one is = (is ≡ []) ⊎ Σ ℕ (λ j → is ≡ j ∷ [])

    shift-one : ∀ {is} → At-most-one is → At-most-one (shift is)
    shift-one (inl refl) = inl refl
    shift-one (inr (j , refl)) = inr (suc j , refl)

    -- With distinct heads, inversion never postpones: it either reports
    -- an error or commits to one clause.
    distinct-decides : ∀ {cs} h → Distinct cs → At-most-one (candidates h cs)
    distinct-decides h [] = inl refl
    distinct-decides h (cons {c} {cs} {k} recorded later rest) = go (known c) recorded
      where
        go : ∀ m → m ≡ just k → At-most-one (step m h (candidates h cs))
        go (just .k) refl with decide k h
        ... | yes refl = inr (zero , shift-zero (avoided later))
          where
            shift-zero : ∀ {is : List ℕ} → is ≡ [] → zero ∷ shift is ≡ zero ∷ []
            shift-zero refl = refl
        ... | no _ = shift-one (distinct-decides h rest)

    -- A clause whose body is injective on the arguments it matches.
    Injective : Clause A V H → Set
    Injective c = ∀ x y → matches c x ≡ true → matches c y ≡ true → body c x ≡ body c y → x ≡ y

    same-clause : ∀ {cs x y i v} → All Injective cs → Fires cs x i v → Fires cs y i v → x ≡ y
    same-clause {x = x} {y} (inj ∷ _) (here mx refl) (here my same) = inj x y mx my (flip same)
    same-clause (_ ∷ inj) (there _ fx) (there _ fy) = same-clause inj fx fy

    -- Distinct heads and injective bodies: the committed clause has a
    -- unique solution, so inversion finds the only one.
    unique : ∀ {cs x y i j v} → All Valid cs → Distinct cs → All Injective cs →
      Fires cs x i v → Fires cs y j v → x ≡ y
    unique {cs} {v = v} valid distinct inj fx fy with distinct-decides (head v) distinct
    ... | inl empty = absurd (none valid empty fx)
    ... | inr (k , single) = same-clause inj fx (align (commit valid single fx) (commit valid single fy) fy)
      where
        align : ∀ {i j k y} → i ≡ k → j ≡ k → Fires cs y j v → Fires cs y i v
        align refl refl f = f

  -- Concrete clauses over ℕ with results in a three-element type.
  module Examples where
    data Three : Set where
      a b c : Three

    decide-three : (x y : Three) → Dec (x ≡ y)
    decide-three a a = yes refl
    decide-three a b = no (λ ())
    decide-three a c = no (λ ())
    decide-three b a = no (λ ())
    decide-three b b = yes refl
    decide-three b c = no (λ ())
    decide-three c a = no (λ ())
    decide-three c b = no (λ ())
    decide-three c c = yes refl

    id : Three → Three
    id x = x

    open Inversion {ℕ} {Three} {Three} id decide-three using (Fires; here; there; candidates)

    is-zero is-suc : ℕ → Bool
    is-zero zero = true
    is-zero (suc _) = false
    is-suc zero = false
    is-suc (suc _) = true

    returns : Maybe Three → Three → Clause ℕ Three Three
    returns h r = record { matches = λ _ → true ; body = λ _ → r ; known = h }

    on-zero : Maybe Three → Three → Clause ℕ Three Three
    on-zero h r = record { matches = is-zero ; body = λ _ → r ; known = h }

    -- f zero = a; f (suc n) = b. Heads are distinct, so `f ?x ≟ a`
    -- commits to the first clause and ?x := zero.
    f : List (Clause ℕ Three Three)
    f = on-zero (just a) a ∷ returns (just b) b ∷ []

    f-solved : ∀ {x i} → Fires f x i a → x ≡ zero
    f-solved (here {x = zero} _ _) = refl
    f-solved (here {x = suc _} () _)
    f-solved (there _ (here _ ()))
    f-solved (there _ (there _ ()))

    -- g zero = a; g (suc n) = a. Both clauses are candidates for a, and
    -- each has a solution, so committing to either loses the other.
    g : List (Clause ℕ Three Three)
    g = on-zero (just a) a ∷ returns (just a) a ∷ []

    g-two : Fires g zero zero a × Fires g (suc zero) (suc zero) a
    g-two = here refl refl , there refl (here refl refl)

    -- h zero = a; h (suc n) = k n with k n = a. The second head is
    -- unknown. Only the first clause records head a, yet the second
    -- clause also solves `h ?x ≟ a`: unknown heads must be candidates.
    h : List (Clause ℕ Three Three)
    h = on-zero (just a) a ∷ returns nothing a ∷ []

    h-candidates : candidates a h ≡ zero ∷ suc zero ∷ []
    h-candidates = refl

    h-second : Fires h (suc zero) (suc zero) a
    h-second = there refl (here refl refl)

-- A field of a known record is one fixed function. Equal arguments give equal
-- results, so solving the arguments first is sound. The converse fails when
-- the function ignores part of its argument.
module KnownRecord where
  record Relation (A : Set) : Set₁ where
    constructor relation
    field
      relate : A → A → Set
  open Relation using (relate)

  arguments-suffice : ∀ {A} (r : Relation A) {x x′ y y′ : A} →
                      x ≡ x′ → y ≡ y′ → relate r x y ≡ relate r x′ y′
  arguments-suffice r refl refl = refl

  by-first : Relation (Σ ℕ (λ _ → ℕ))
  by-first = relation (λ p q → Σ.fst p ≡ Σ.fst q)

  ignored : (m n k : ℕ) →
            relate by-first (0 , m) (1 , k) ≡ relate by-first (0 , n) (1 , k)
  ignored m n k = refl
