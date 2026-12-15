{-# OPTIONS --safe --without-K #-}

module clauses_literals where

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)
open import clauses_refinement using (_++_; size; _⟨_⟩; fields-first; earlier-shifted; size-++; no-fields)

------------------------------------------------------------------------
-- A literal split covers through its fallback

-- `split_literal` in `clauses.ml` splits a column of literal patterns into
-- one branch per literal that some row names and a fallback branch. A
-- literal branch takes the rows with that literal and the rows without a
-- literal in the column. The fallback takes only the rows without one,
-- and it is compiled, and must cover, on its own.
--
-- The model has columns of literals, written as numbers, and patterns that
-- are a literal or a variable. It splits the first column. It proves:
--
-- * `cover-sound`: when the checker succeeds, every list of values
--   matches some row. Every value outside the named literals reaches the
--   fallback, and the fallback must cover, so the proof needs no case on
--   the value.
-- * `fresh-unmatched`: if no row has a variable in the first column, a
--   value larger than every named literal matches no row. So a catch-all
--   is required, and `no-fallback-rejected` shows that the checker refuses
--   such a matrix.
--
-- Agda reads a natural-number literal pattern as constructors when
-- NATURAL is bound; this model is for the other literal types, such as
-- strings and characters. Constructor columns, types, and the order of
-- the merged rows are omitted; first-match order matters only for which
-- row is chosen, not for whether one exists. This is a specification of
-- the rule, not a refinement proof of `clauses.ml`.
module LiteralCoverage where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.Nat using (_==_)

  data LPat : Set where
    any : LPat
    lit : ℕ → LPat

  infixr 6 _∧_

  _∧_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ _ = false

  ∧-left : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
  ∧-left {true} _ = refl
  ∧-left {false} ()

  ∧-right : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
  ∧-right {true} p = p
  ∧-right {false} ()

  hit : LPat → ℕ → Bool
  hit any _ = true
  hit (lit n) m = n == m

  hits : List LPat → List ℕ → Bool
  hits [] [] = true
  hits [] (_ ∷ _) = false
  hits (_ ∷ _) [] = false
  hits (p ∷ ps) (v ∷ vs) = hit p v ∧ hits ps vs

  -- Some row matches the values.
  data Hit (vs : List ℕ) : List (List LPat) → Set where
    now : ∀ {row rows} → hits row vs ≡ true → Hit vs (row ∷ rows)
    later : ∀ {row rows} → Hit vs rows → Hit vs (row ∷ rows)

  -- The literals that the first column names.
  named : List (List LPat) → List ℕ
  named [] = []
  named ([] ∷ rows) = named rows
  named ((any ∷ _) ∷ rows) = named rows
  named ((lit n ∷ _) ∷ rows) = n ∷ named rows

  -- The rows of the branch for literal n, without the column.
  select : ℕ → List (List LPat) → List (List LPat)
  select n [] = []
  select n ([] ∷ rows) = select n rows
  select n ((any ∷ ps) ∷ rows) = ps ∷ select n rows
  select n ((lit m ∷ ps) ∷ rows) with m == n
  ... | true = ps ∷ select n rows
  ... | false = select n rows

  -- The rows of the fallback, without the column.
  fallback : List (List LPat) → List (List LPat)
  fallback [] = []
  fallback ([] ∷ rows) = fallback rows
  fallback ((any ∷ ps) ∷ rows) = ps ∷ fallback rows
  fallback ((lit _ ∷ _) ∷ rows) = fallback rows

  all-any : ℕ → List LPat → Bool
  all-any zero [] = true
  all-any (suc n) (any ∷ ps) = all-any n ps
  all-any _ _ = false

  mutual
    cover : ℕ → ℕ → List (List LPat) → Bool
    cover zero n rows = false
    cover (suc fuel) n [] = false
    cover (suc fuel) n (row ∷ rows) with all-any n row
    ... | true = true
    ... | false = split fuel n (row ∷ rows)

    split : ℕ → ℕ → List (List LPat) → Bool
    split fuel zero rows = false
    split fuel (suc n) rows =
      branches fuel n rows (named rows) ∧ cover fuel n (fallback rows)

    branches : ℕ → ℕ → List (List LPat) → List ℕ → Bool
    branches fuel n rows [] = true
    branches fuel n rows (k ∷ ks) =
      cover fuel n (select k rows) ∧ branches fuel n rows ks

  count : List ℕ → ℕ
  count [] = zero
  count (_ ∷ vs) = suc (count vs)

  suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-injective refl = refl

  all-any-hits : ∀ n row vs → all-any n row ≡ true → count vs ≡ n → hits row vs ≡ true
  all-any-hits zero [] [] _ _ = refl
  all-any-hits zero [] (_ ∷ _) _ ()
  all-any-hits zero (_ ∷ _) _ () _
  all-any-hits (suc n) [] _ () _
  all-any-hits (suc n) (lit _ ∷ _) _ () _
  all-any-hits (suc n) (any ∷ ps) [] _ ()
  all-any-hits (suc n) (any ∷ ps) (v ∷ vs) p same =
    all-any-hits n ps vs p (suc-injective same)

  -- A fallback row matches whatever value the column holds.
  fallback-sound : ∀ v ws rows → Hit ws (fallback rows) → Hit (v ∷ ws) rows
  fallback-sound v ws [] ()
  fallback-sound v ws ([] ∷ rows) found = later (fallback-sound v ws rows found)
  fallback-sound v ws ((any ∷ ps) ∷ rows) (now m) = now m
  fallback-sound v ws ((any ∷ ps) ∷ rows) (later found) =
    later (fallback-sound v ws rows found)
  fallback-sound v ws ((lit _ ∷ _) ∷ rows) found =
    later (fallback-sound v ws rows found)

  mutual
    cover-sound : ∀ fuel n rows → cover fuel n rows ≡ true →
      ∀ vs → count vs ≡ n → Hit vs rows
    cover-sound zero n rows () vs same
    cover-sound (suc fuel) n [] () vs same
    cover-sound (suc fuel) n (row ∷ rows) ok vs same with all-any n row in every
    ... | true = now (all-any-hits n row vs every same)
    ... | false = split-sound fuel n (row ∷ rows) ok vs same

    split-sound : ∀ fuel n rows → split fuel n rows ≡ true →
      ∀ vs → count vs ≡ n → Hit vs rows
    split-sound fuel zero rows () vs same
    split-sound fuel (suc n) rows ok [] ()
    split-sound fuel (suc n) rows ok (v ∷ ws) same =
      fallback-sound v ws rows
        (cover-sound fuel n (fallback rows)
          (∧-right {branches fuel n rows (named rows)} ok) ws (suc-injective same))

  -- Without a variable in the first column, no finite list of literal
  -- rows covers: one more than their sum is named by none of them.
  data Empty : Set where

  sum : List ℕ → ℕ
  sum [] = zero
  sum (n ∷ ns) = n + sum ns

  no-variable : List (List LPat) → Bool
  no-variable [] = true
  no-variable ([] ∷ rows) = no-variable rows
  no-variable ((any ∷ _) ∷ rows) = false
  no-variable ((lit _ ∷ _) ∷ rows) = no-variable rows

  data _≤_ : ℕ → ℕ → Set where
    z≤n : ∀ {n} → zero ≤ n
    s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

  ≤-+ : ∀ m n → m ≤ (m + n)
  ≤-+ zero n = z≤n
  ≤-+ (suc m) n = s≤s (≤-+ m n)

  ≤-shift : ∀ m n k → n ≤ k → n ≤ (m + k)
  ≤-shift zero n k p = p
  ≤-shift (suc m) n k p = ≤-suc (≤-shift m n k p)
    where
      ≤-suc : ∀ {a b} → a ≤ b → a ≤ suc b
      ≤-suc z≤n = z≤n
      ≤-suc (s≤s q) = s≤s (≤-suc q)

  -- A literal at most the bound differs from one more than the bound.
  ≢-above : ∀ m n → m ≤ n → (m == suc n) ≡ false
  ≢-above zero n _ = refl
  ≢-above (suc m) (suc n) (s≤s p) = ≢-above m n p

  -- Row by row: every row names a literal at most `bound` in the first
  -- column, so `suc bound` misses them all.
  data Misses (bound : ℕ) : List (List LPat) → Set where
    done : Misses bound []
    skip-empty : ∀ {rows} → Misses bound rows → Misses bound ([] ∷ rows)
    skip-lit : ∀ {m ps rows} → m ≤ bound → Misses bound rows →
      Misses bound ((lit m ∷ ps) ∷ rows)

  misses-none : ∀ bound ws rows → Misses bound rows → Hit (suc bound ∷ ws) rows → Empty
  misses-none bound ws [] done ()
  misses-none bound ws ([] ∷ rows) (skip-empty rest) (now ())
  misses-none bound ws ([] ∷ rows) (skip-empty rest) (later found) =
    misses-none bound ws rows rest found
  misses-none bound ws ((lit m ∷ ps) ∷ rows) (skip-lit le rest) (now m-hits) =
    clash (≢-above m bound le) m-hits
    where
      clash : ∀ {b} → b ≡ false → (b ∧ hits ps ws) ≡ true → Empty
      clash refl ()
  misses-none bound ws ((lit m ∷ ps) ∷ rows) (skip-lit le rest) (later found) =
    misses-none bound ws rows rest found

  weaken : ∀ {b b′ rows} → (∀ {k} → k ≤ b → k ≤ b′) → Misses b rows → Misses b′ rows
  weaken f done = done
  weaken f (skip-empty r) = skip-empty (weaken f r)
  weaken f (skip-lit le r) = skip-lit (f le) (weaken f r)

  sum-misses : ∀ rows → no-variable rows ≡ true → Misses (sum (named rows)) rows
  sum-misses [] _ = done
  sum-misses ([] ∷ rows) p = skip-empty (sum-misses rows p)
  sum-misses ((any ∷ _) ∷ rows) ()
  sum-misses ((lit m ∷ ps) ∷ rows) p =
    skip-lit (≤-+ m (sum (named rows)))
      (weaken (≤-shift m _ _) (sum-misses rows p))

  fresh-unmatched : ∀ rows ws → no-variable rows ≡ true →
    Hit (suc (sum (named rows)) ∷ ws) rows → Empty
  fresh-unmatched rows ws p =
    misses-none (sum (named rows)) ws rows (sum-misses rows p)

  -- The checker refuses such a matrix: its fallback has no rows.
  fallback-empty : ∀ rows → no-variable rows ≡ true → fallback rows ≡ []
  fallback-empty [] _ = refl
  fallback-empty ([] ∷ rows) p = fallback-empty rows p
  fallback-empty ((any ∷ _) ∷ rows) ()
  fallback-empty ((lit _ ∷ _) ∷ rows) p = fallback-empty rows p

  cover-empty : ∀ fuel n → cover fuel n [] ≡ false
  cover-empty zero n = refl
  cover-empty (suc fuel) n = refl

  ∧-false : ∀ a → (a ∧ false) ≡ false
  ∧-false true = refl
  ∧-false false = refl

  no-fallback-rejected : ∀ fuel n rows → no-variable rows ≡ true →
    split fuel (suc n) rows ≡ false
  no-fallback-rejected fuel n rows p
    rewrite fallback-empty rows p | cover-empty fuel n =
    ∧-false (branches fuel n rows (named rows))

  -- f "a" = …; f "b" = …, written with 1 and 2, is rejected; adding
  -- f _ = … is accepted.
  _ : cover 4 1 ((lit 1 ∷ []) ∷ (lit 2 ∷ []) ∷ []) ≡ false
  _ = refl

  _ : cover 4 1 ((lit 1 ∷ []) ∷ (lit 2 ∷ []) ∷ (any ∷ []) ∷ []) ≡ true
  _ = refl

------------------------------------------------------------------------
-- Constructor and literal columns together, with absurd patterns

-- `Coverage` splits constructor columns and `LiteralCoverage` splits
-- literal columns. A definition usually has both, as in
-- `f true _ = …; f false "a" = …; f false _ = …`, and may have absurd
-- clauses, as in `g (inj₁ ()) ; g (inj₂ n) = n`. This section checks such
-- a matrix in one model. A column has a datatype, split into one branch
-- per constructor, or a literal type, split into one branch per named
-- literal and a fallback. An absurd pattern matches no value and is
-- dropped by every split, and a datatype without constructors splits into
-- no branches. The section proves:
--
-- * `cover-sound`: when the checker succeeds, every list of closed values
--   of the column types matches some row.
-- * `clean-match`: a matching row contains no absurd pattern, so the
--   clause that runs always has a body. An absurd clause is never chosen.
-- * Evaluated examples: the two definitions above are covered. Without
--   its fallback row the first is refused, and so is an absurd pattern at
--   an inhabited type.
--
-- The model splits the first column, runs on fuel, and omits indices,
-- so an absurd pattern is accepted only at a datatype without
-- constructors, not at one whose constructors unification rules out. It
-- does not check that an absurd pattern stands at an empty type; such a
-- row is only dropped, which keeps coverage sound. It is a specification
-- of coverage, not a refinement proof of `clauses.ml`.
module MixedCoverage where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.Nat using (_==_)
  open import Agda.Builtin.Sigma using (Σ; _,_)

  data Ty : Set where
    data-ty : ℕ → Ty
    lit-ty : Ty

  data Pat : Set where
    var : Pat
    pcon : ℕ → List Pat → Pat
    plit : ℕ → Pat
    absurd : Pat

  data Val : Set where
    vcon : ℕ → List Val → Val
    vlit : ℕ → Val

  infixr 6 _∧_

  _∧_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ b = false

  match : Pat → Val → Bool
  matches : List Pat → List Val → Bool

  match var v = true
  match (pcon c ps) (vcon d vs) = (c == d) ∧ matches ps vs
  match (pcon c ps) (vlit _) = false
  match (plit n) (vlit m) = n == m
  match (plit n) (vcon _ _) = false
  match absurd v = false

  matches [] [] = true
  matches [] (v ∷ vs) = false
  matches (p ∷ ps) [] = false
  matches (p ∷ ps) (v ∷ vs) = match p v ∧ matches ps vs

  module Signature (ctors : ℕ → List (Σ ℕ (λ _ → List Ty))) where
    Ctor : Set
    Ctor = Σ ℕ (λ _ → List Ty)

    data _∈ᶜ_ (x : Ctor) : List Ctor → Set where
      here : ∀ {xs} → x ∈ᶜ (x ∷ xs)
      there : ∀ {y xs} → x ∈ᶜ xs → x ∈ᶜ (y ∷ xs)

    -- Closed values of a type.
    data Typed : Val → Ty → Set
    data AllTyped : List Val → List Ty → Set

    data Typed where
      typed-con : ∀ {T c As args} → (c , As) ∈ᶜ ctors T → AllTyped args As →
        Typed (vcon c args) (data-ty T)
      typed-lit : ∀ {n} → Typed (vlit n) lit-ty

    data AllTyped where
      none : AllTyped [] []
      cons : ∀ {v vs T Ts} → Typed v T → AllTyped vs Ts → AllTyped (v ∷ vs) (T ∷ Ts)

    count : ∀ {A : Set} → List A → ℕ
    count [] = 0
    count (_ ∷ xs) = suc (count xs)

    variables : ℕ → List Pat
    variables zero = []
    variables (suc k) = var ∷ variables k

    all-variables : ℕ → List Pat → Bool
    all-variables zero [] = true
    all-variables (suc n) (var ∷ ps) = all-variables n ps
    all-variables _ _ = false

    -- The rows of the branch for constructor c with k arguments.
    specialize : ℕ → ℕ → List (List Pat) → List (List Pat)
    specialize c k [] = []
    specialize c k ([] ∷ rows) = specialize c k rows
    specialize c k ((var ∷ ps) ∷ rows) = (variables k ++ ps) ∷ specialize c k rows
    specialize c k ((pcon d qs ∷ ps) ∷ rows) with (d == c) ∧ (count qs == k)
    ... | true = (qs ++ ps) ∷ specialize c k rows
    ... | false = specialize c k rows
    specialize c k ((plit _ ∷ _) ∷ rows) = specialize c k rows
    specialize c k ((absurd ∷ _) ∷ rows) = specialize c k rows

    -- The literals that the first column names, the rows of the branch for
    -- literal n, and the rows of the fallback.
    named : List (List Pat) → List ℕ
    named [] = []
    named ((plit n ∷ _) ∷ rows) = n ∷ named rows
    named (_ ∷ rows) = named rows

    select : ℕ → List (List Pat) → List (List Pat)
    select n [] = []
    select n ([] ∷ rows) = select n rows
    select n ((var ∷ ps) ∷ rows) = ps ∷ select n rows
    select n ((plit m ∷ ps) ∷ rows) with m == n
    ... | true = ps ∷ select n rows
    ... | false = select n rows
    select n ((pcon _ _ ∷ _) ∷ rows) = select n rows
    select n ((absurd ∷ _) ∷ rows) = select n rows

    fallback : List (List Pat) → List (List Pat)
    fallback [] = []
    fallback ((var ∷ ps) ∷ rows) = ps ∷ fallback rows
    fallback (_ ∷ rows) = fallback rows

    cover : ℕ → List Ty → List (List Pat) → Bool
    split : ℕ → List Ty → List (List Pat) → Bool
    branches : ℕ → List Ty → List (List Pat) → List Ctor → Bool
    literals : ℕ → List Ty → List (List Pat) → List ℕ → Bool

    cover zero Ts rows = false
    cover (suc fuel) Ts [] = false
    cover (suc fuel) Ts (row ∷ rows) with all-variables (count Ts) row
    ... | true = true
    ... | false = split fuel Ts (row ∷ rows)

    split fuel [] rows = false
    split fuel (data-ty T ∷ Ts) rows = branches fuel Ts rows (ctors T)
    split fuel (lit-ty ∷ Ts) rows =
      literals fuel Ts rows (named rows) ∧ cover fuel Ts (fallback rows)

    branches fuel Ts rows [] = true
    branches fuel Ts rows ((c , As) ∷ cs) =
      cover fuel (As ++ Ts) (specialize c (count As) rows) ∧ branches fuel Ts rows cs

    literals fuel Ts rows [] = true
    literals fuel Ts rows (n ∷ ns) = cover fuel Ts (select n rows) ∧ literals fuel Ts rows ns

    -- Facts about booleans, lists, and matching.
    ∧-left : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
    ∧-left {true} _ = refl
    ∧-left {false} ()

    ∧-right : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
    ∧-right {true} p = p
    ∧-right {false} ()

    ∧-assoc : ∀ a b c → ((a ∧ b) ∧ c) ≡ (a ∧ (b ∧ c))
    ∧-assoc true b c = refl
    ∧-assoc false b c = refl

    cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
    cong f refl = refl

    sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
    sym refl = refl

    trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
    trans refl q = q

    suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
    suc-injective refl = refl

    ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
    ==-sound zero zero _ = refl
    ==-sound (suc m) (suc n) p = cong suc (==-sound m n p)

    typed-count : ∀ {vs Ts} → AllTyped vs Ts → count vs ≡ count Ts
    typed-count none = refl
    typed-count (cons _ vs) = cong suc (typed-count vs)

    typed-++ : ∀ {as bs As Bs} → AllTyped as As → AllTyped bs Bs →
      AllTyped (as ++ bs) (As ++ Bs)
    typed-++ none bs = bs
    typed-++ (cons a as) bs = cons a (typed-++ as bs)

    matches-++ : ∀ xs ys as bs → count xs ≡ count as →
      matches (xs ++ ys) (as ++ bs) ≡ (matches xs as ∧ matches ys bs)
    matches-++ [] ys [] bs same = refl
    matches-++ (x ∷ xs) ys (a ∷ as) bs same
      rewrite matches-++ xs ys as bs (suc-injective same) =
      sym (∧-assoc (match x a) (matches xs as) (matches ys bs))

    variables-count : ∀ k → count (variables k) ≡ k
    variables-count zero = refl
    variables-count (suc k) = cong suc (variables-count k)

    variables-match : ∀ vs → matches (variables (count vs)) vs ≡ true
    variables-match [] = refl
    variables-match (v ∷ vs) = variables-match vs

    all-variables-match : ∀ n row vs → all-variables n row ≡ true → count vs ≡ n →
      matches row vs ≡ true
    all-variables-match zero [] [] yes same = refl
    all-variables-match (suc n) (var ∷ ps) (v ∷ vs) yes same =
      all-variables-match n ps vs yes (suc-injective same)
    all-variables-match zero [] (_ ∷ _) _ ()
    all-variables-match zero (p ∷ ps) vs () same
    all-variables-match (suc n) [] vs () same
    all-variables-match (suc n) (var ∷ ps) [] _ ()
    all-variables-match (suc n) (pcon c qs ∷ ps) vs () same
    all-variables-match (suc n) (plit _ ∷ ps) vs () same
    all-variables-match (suc n) (absurd ∷ ps) vs () same

    -- Some row matches the values.
    data Some (vs : List Val) : List (List Pat) → Set where
      now : ∀ {row rows} → matches row vs ≡ true → Some vs (row ∷ rows)
      later : ∀ {row rows} → Some vs rows → Some vs (row ∷ rows)

    -- A matching row of a constructor branch comes from a matching row.
    specialize-sound : ∀ c args ws rows →
      Some (args ++ ws) (specialize c (count args) rows) → Some (vcon c args ∷ ws) rows
    specialize-sound c args ws [] ()
    specialize-sound c args ws ([] ∷ rows) found =
      later (specialize-sound c args ws rows found)
    specialize-sound c args ws ((var ∷ ps) ∷ rows) (now m) =
      now (trans (sym (cong (_∧ matches ps ws) (variables-match args)))
        (trans (sym (matches-++ (variables (count args)) ps args ws
          (variables-count (count args)))) m))
    specialize-sound c args ws ((var ∷ ps) ∷ rows) (later found) =
      later (specialize-sound c args ws rows found)
    specialize-sound c args ws ((pcon d qs ∷ ps) ∷ rows) found
      with (d == c) ∧ (count qs == count args) in chosen
    specialize-sound c args ws ((pcon d qs ∷ ps) ∷ rows) (now m) | true =
      now (trans (cong (λ b → (b ∧ matches qs args) ∧ matches ps ws)
                   (∧-left {d == c} {count qs == count args} chosen))
            (trans (sym (matches-++ qs ps args ws
                          (==-sound (count qs) (count args)
                            (∧-right {d == c} {count qs == count args} chosen))))
              m))
    specialize-sound c args ws ((pcon d qs ∷ ps) ∷ rows) (later found) | true =
      later (specialize-sound c args ws rows found)
    ... | false = later (specialize-sound c args ws rows found)
    specialize-sound c args ws ((plit _ ∷ _) ∷ rows) found =
      later (specialize-sound c args ws rows found)
    specialize-sound c args ws ((absurd ∷ _) ∷ rows) found =
      later (specialize-sound c args ws rows found)

    -- A fallback row matches whatever literal the column holds.
    fallback-sound : ∀ v ws rows → Some ws (fallback rows) → Some (v ∷ ws) rows
    fallback-sound v ws [] ()
    fallback-sound v ws ([] ∷ rows) found = later (fallback-sound v ws rows found)
    fallback-sound v ws ((var ∷ ps) ∷ rows) (now m) = now m
    fallback-sound v ws ((var ∷ ps) ∷ rows) (later found) =
      later (fallback-sound v ws rows found)
    fallback-sound v ws ((pcon _ _ ∷ _) ∷ rows) found = later (fallback-sound v ws rows found)
    fallback-sound v ws ((plit _ ∷ _) ∷ rows) found = later (fallback-sound v ws rows found)
    fallback-sound v ws ((absurd ∷ _) ∷ rows) found = later (fallback-sound v ws rows found)

    branch-at : ∀ fuel Ts rows cs {c As} → branches fuel Ts rows cs ≡ true →
      (c , As) ∈ᶜ cs → cover fuel (As ++ Ts) (specialize c (count As) rows) ≡ true
    branch-at fuel Ts rows ((c , As) ∷ cs) ok here = ∧-left ok
    branch-at fuel Ts rows ((d , Bs) ∷ cs) ok (there member) =
      branch-at fuel Ts rows cs
        (∧-right {cover fuel (Bs ++ Ts) (specialize d (count Bs) rows)} ok) member

    -- When the checker succeeds, every closed argument list matches a row.
    cover-sound : ∀ fuel Ts rows → cover fuel Ts rows ≡ true →
      ∀ vs → AllTyped vs Ts → Some vs rows
    split-sound : ∀ fuel Ts rows → split fuel Ts rows ≡ true →
      ∀ vs → AllTyped vs Ts → Some vs rows

    cover-sound zero Ts rows () vs typed-vs
    cover-sound (suc fuel) Ts [] () vs typed-vs
    cover-sound (suc fuel) Ts (row ∷ rows) ok vs typed-vs
      with all-variables (count Ts) row in every
    ... | true = now (all-variables-match (count Ts) row vs every (typed-count typed-vs))
    ... | false = split-sound fuel Ts (row ∷ rows) ok vs typed-vs

    split-sound fuel [] rows () vs typed-vs
    split-sound fuel (data-ty T ∷ Ts) rows ok (vcon c args ∷ ws)
      (cons (typed-con {As = As} member typed-args) typed-ws)
      with cover-sound fuel (As ++ Ts) (specialize c (count As) rows)
             (branch-at fuel Ts rows (ctors T) ok member)
             (args ++ ws) (typed-++ typed-args typed-ws)
    ... | found rewrite sym (typed-count typed-args) = specialize-sound c args ws rows found
    split-sound fuel (lit-ty ∷ Ts) rows ok (v ∷ ws) (cons _ typed-ws) =
      fallback-sound v ws rows
        (cover-sound fuel Ts (fallback rows)
          (∧-right {literals fuel Ts rows (named rows)} ok) ws typed-ws)

  -- A matching row has no absurd pattern: absurd matches nothing.
  clean : Pat → Bool
  cleans : List Pat → Bool

  clean var = true
  clean (pcon c ps) = cleans ps
  clean (plit _) = true
  clean absurd = false

  cleans [] = true
  cleans (p ∷ ps) = clean p ∧ cleans ps

  ∧-both : ∀ {a b} → (a ∧ b) ≡ true → Σ (a ≡ true) (λ _ → b ≡ true)
  ∧-both {true} p = refl , p
  ∧-both {false} ()

  ∧-intro : ∀ {a b} → a ≡ true → b ≡ true → (a ∧ b) ≡ true
  ∧-intro refl refl = refl

  clean-match : ∀ p v → match p v ≡ true → clean p ≡ true
  cleans-matches : ∀ ps vs → matches ps vs ≡ true → cleans ps ≡ true

  clean-match var v _ = refl
  clean-match (pcon c ps) (vcon d vs) m with ∧-both {c == d} m
  ... | _ , rest = cleans-matches ps vs rest
  clean-match (pcon c ps) (vlit _) ()
  clean-match (plit n) _ _ = refl
  clean-match absurd v ()

  cleans-matches [] [] _ = refl
  cleans-matches [] (_ ∷ _) ()
  cleans-matches (p ∷ ps) [] ()
  cleans-matches (p ∷ ps) (v ∷ vs) m with ∧-both {match p v} m
  ... | first , rest = ∧-intro (clean-match p v first) (cleans-matches ps vs rest)

-- Booleans (0), sums of ℕ-like literals (1), and the empty type (2).
module MixedExamples where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.Sigma using (Σ; _,_)
  open MixedCoverage using (Ty; data-ty; lit-ty; var; pcon; plit; absurd; module Signature)

  sig : ℕ → List (Σ ℕ (λ _ → List Ty))
  sig zero = (0 , []) ∷ (1 , []) ∷ []
  sig (suc zero) = (0 , data-ty 2 ∷ []) ∷ (1 , lit-ty ∷ []) ∷ []
  sig (suc (suc _)) = []

  open Signature sig using (cover)

  -- f true _ = …; f false "a" = …; f false _ = …, with "a" written 7.
  _ : cover 8 (data-ty 0 ∷ lit-ty ∷ [])
        ((pcon 0 [] ∷ var ∷ []) ∷ (pcon 1 [] ∷ plit 7 ∷ []) ∷ (pcon 1 [] ∷ var ∷ []) ∷ [])
      ≡ true
  _ = refl

  -- Without the last row the literal column has no fallback.
  _ : cover 8 (data-ty 0 ∷ lit-ty ∷ [])
        ((pcon 0 [] ∷ var ∷ []) ∷ (pcon 1 [] ∷ plit 7 ∷ []) ∷ [])
      ≡ false
  _ = refl

  -- g (inj₁ ()); g (inj₂ s) = …: the empty type splits into no branches.
  _ : cover 8 (data-ty 1 ∷ [])
        ((pcon 0 (absurd ∷ []) ∷ []) ∷ (pcon 1 (var ∷ []) ∷ []) ∷ [])
      ≡ true
  _ = refl

  -- An absurd pattern at a Bool column covers nothing.
  _ : cover 8 (data-ty 0 ∷ []) ((absurd ∷ []) ∷ []) ≡ false
  _ = refl
