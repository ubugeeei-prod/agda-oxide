{-# OPTIONS --safe --without-K #-}

module eval_limits where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.List using (List; []; _∷_)
open import eval_bounds using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-step)

-- Each live slot carries an exclusive upper bound for its free levels.
-- A skipped slot cannot be used to construct a Live witness. This assumes
-- the syntax analysis marks every read, including under binders.
module TransportScope where
  larger : ℕ → ℕ → ℕ
  larger zero n = n
  larger (suc m) zero = suc m
  larger (suc m) (suc n) = suc (larger m n)

  first : ∀ m n → m ≤ larger m n
  first zero _ = z≤n
  first (suc m) zero = ≤-refl (suc m)
  first (suc m) (suc n) = s≤s (first m n)

  second : ∀ m n → n ≤ larger m n
  second zero n = ≤-refl n
  second (suc m) zero = z≤n
  second (suc m) (suc n) = s≤s (second m n)

  bound : List (Maybe ℕ) → ℕ
  bound [] = zero
  bound (nothing ∷ xs) = bound xs
  bound (just n ∷ xs) = larger n (bound xs)

  data Live (i : ℕ) : List (Maybe ℕ) → Set where
    read : ∀ {n xs} → suc i ≤ n → Live i (just n ∷ xs)
    next : ∀ {x xs} → Live i xs → Live i (x ∷ xs)

  fresh : ∀ {i xs} → Live i xs → suc i ≤ bound xs
  fresh (read {n} {xs} p) = ≤-trans p (first n (bound xs))
  fresh (next {nothing} p) = fresh p
  fresh (next {just n} {xs} p) = ≤-trans (fresh p) (second n (bound xs))

  -- A component needs the comparison only. A failed live slot
  -- decides it without a walk over the remaining captures.
  within : ℕ → ℕ → Bool
  within zero _ = true
  within (suc _) zero = false
  within (suc n) (suc size) = within n size

  both : Bool → Bool → Bool
  both false _ = false
  both true b = b

  within-larger : ∀ m n size →
    both (within m size) (within n size) ≡ within (larger m n) size
  within-larger zero n size = refl
  within-larger (suc m) zero zero = refl
  within-larger (suc m) (suc n) zero = refl
  within-larger (suc m) zero (suc size) with within m size
  ... | false = refl
  ... | true = refl
  within-larger (suc m) (suc n) (suc size) = within-larger m n size

  fits : ℕ → List (Maybe ℕ) → Bool
  fits size [] = true
  fits size (nothing ∷ xs) = fits size xs
  fits size (just n ∷ xs) = both (within n size) (fits size xs)

  fits-agrees : ∀ size xs → fits size xs ≡ within (bound xs) size
  fits-agrees size [] = refl
  fits-agrees size (nothing ∷ xs) = fits-agrees size xs
  fits-agrees size (just n ∷ xs) rewrite fits-agrees size xs =
    within-larger n (bound xs) size

  -- A variable with an empty spine is the only contribution at its
  -- root. All three queries can use the same exclusive upper bound.
  bare-bound : ∀ level → bound (just (suc level) ∷ []) ≡ suc level
  bare-bound level = refl

  bare-fits : ∀ level size →
    fits size (just (suc level) ∷ []) ≡ within (suc level) size
  bare-fits level size = fits-agrees size (just (suc level) ∷ [])

  -- Identity environments store levels n - 1 down to zero. A false
  -- bit skips one cell. Once a true bit is reached, no later choice
  -- of live slots can increase that cell's exclusive upper bound.
  identity : ℕ → List Bool → List (Maybe ℕ)
  identity zero _ = []
  identity (suc n) [] = []
  identity (suc n) (false ∷ xs) = nothing ∷ identity n xs
  identity (suc n) (true ∷ xs) = just (suc n) ∷ identity n xs

  dominates : ∀ {m n} → m ≤ n → larger n m ≡ n
  dominates {n = zero} z≤n = refl
  dominates {n = suc _} z≤n = refl
  dominates (s≤s p) rewrite dominates p = refl

  identity-ceiling : ∀ n xs → bound (identity n xs) ≤ n
  identity-ceiling zero xs = z≤n
  identity-ceiling (suc n) [] = z≤n
  identity-ceiling (suc n) (false ∷ xs) = ≤-step (identity-ceiling n xs)
  identity-ceiling (suc n) (true ∷ xs)
    rewrite dominates (≤-step (identity-ceiling n xs)) = ≤-refl (suc n)

  identity-bound : ∀ n xs →
    bound (identity (suc n) (true ∷ xs)) ≡ suc n
  identity-bound n xs = dominates (≤-step (identity-ceiling n xs))

  identity-fits : ∀ n xs size →
    fits size (identity (suc n) (true ∷ xs)) ≡ within (suc n) size
  identity-fits n xs size
    rewrite fits-agrees size (identity (suc n) (true ∷ xs))
          | identity-bound n xs = refl

  -- An exact bound for a completed subtree can answer a component
  -- query at a different ceiling. If the saved prefix is too large,
  -- the suffix need not be read. Its slots remain part of the model.
  append : List (Maybe ℕ) → List (Maybe ℕ) → List (Maybe ℕ)
  append [] ys = ys
  append (x ∷ xs) ys = x ∷ append xs ys

  fits-append : ∀ size xs ys →
    fits size (append xs ys) ≡ both (fits size xs) (fits size ys)
  fits-append size [] ys = refl
  fits-append size (nothing ∷ xs) ys = fits-append size xs ys
  fits-append size (just n ∷ xs) ys with within n size
  ... | false = refl
  ... | true = fits-append size xs ys

  fits-saved : ∀ size xs ys saved → saved ≡ bound xs →
    fits size (append xs ys) ≡ both (within saved size) (fits size ys)
  fits-saved size xs ys .(bound xs) refl
    rewrite fits-append size xs ys | fits-agrees size xs = refl

  -- A completed subtree stores its own bound, independent of the bound
  -- accumulated while inspecting siblings in a previous traversal.
  merge-fresh : ∀ previous {i xs saved} → Live i xs → saved ≡ bound xs →
    suc i ≤ larger previous saved
  merge-fresh previous {xs = xs} live refl =
    ≤-trans (fresh live) (second previous (bound xs))

-- For one fixed value in a comparison with fixed globals, assume the
-- live contributions are determined by the solve and retraction counts.
-- A retry after rollback can reach the same solve count in a new epoch.
module SolvedBounds (slots : ℕ → ℕ → List (Maybe ℕ)) where
  open TransportScope using (Live; bound; larger; merge-fresh; fits; fits-saved;
                             append; both; within)

  fresh-again : ∀ {s r s′ r′ saved i} → s ≡ s′ → r ≡ r′ →
    saved ≡ bound (slots s r) → Live i (slots s′ r′) →
    ∀ previous → suc i ≤ larger previous saved
  fresh-again refl refl done live previous = merge-fresh previous live done

  fits-again : ∀ {s r s′ r′ saved} → s ≡ s′ → r ≡ r′ →
    saved ≡ bound (slots s r) → ∀ size rest →
    fits size (append (slots s′ r′) rest) ≡ both (within saved size) (fits size rest)
  fits-again {s} {r} {saved = n} refl refl done size rest =
    fits-saved size (slots s r) rest n done

-- An independent record-line scope measures its own peak. The caller
-- may still need to account for earlier frames when the scope exits,
-- including on failure. Each bound must cover its own visited depths.
module ScopeDepth where
  open TransportScope using (larger; first; second)

  data Visited (depth outer inner : ℕ) : Set where
    before : depth ≤ outer → Visited depth outer inner
    during : depth ≤ inner → Visited depth outer inner

  restore : ∀ {depth outer inner} → Visited depth outer inner →
            depth ≤ larger outer inner
  restore {outer = x} {inner = y} (before p) = ≤-trans p (first x y)
  restore {outer = x} {inner = y} (during p) = ≤-trans p (second x y)

-- A retained call applies a closed definition to its arguments. Each
-- argument contributes its own bound. If every free level of the image
-- is read through some argument, the argument bounds bound the image,
-- so a live traversal need not force the call. The closedness premise
-- states what the evaluator relies on; it is not derived here.
module RetainedCallBounds
  (Value : Set)
  (Free : ℕ → Value → Set)
  (image : List (Maybe ℕ) → Value)
  (closed : ∀ {i arguments} → Free i (image arguments) →
    TransportScope.Live i arguments)
  where
  open TransportScope using (bound; fresh)

  argument-bound : ∀ {i arguments} → Free i (image arguments) →
    suc i ≤ bound arguments
  argument-bound free = fresh (closed free)

-- Expensive lossy calls kept across the reductions of one declaration
-- (decision 2331). [run e q] is the result of call [q] while the
-- retraction count is [e]. The model assumes that this result is fixed
-- for each count: an assignment only adds a solution or a definition,
-- and consumers force what they read. A retraction or a withheld
-- definition starts a new count. The table remembers the count its
-- entries were completed at and answers only at that count. An
-- evaluation that saw the count change saves nothing.
module RetainedCalls (Epoch Call Result : Set)
    (run : Epoch → Call → Result)
    (same-epoch : (e f : Epoch) → Maybe (e ≡ f))
    (match : (q key : Call) → Maybe (q ≡ key)) where

  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  data Entry (e : Epoch) : Set where
    saved : (key : Call) (v : Result) → run e key ≡ v → Entry e

  record Table : Set where
    constructor table
    field
      epoch : Epoch
      entries : List (Entry epoch)

  search : ∀ {e} → Call → List (Entry e) → Maybe Result
  search q [] = nothing
  search q (saved key v _ ∷ rest) with match q key
  ... | just _ = just v
  ... | nothing = search q rest

  find : Epoch → Call → Table → Maybe Result
  find now q (table e entries) with same-epoch e now
  ... | just _ = search q entries
  ... | nothing = nothing

  -- The evaluator falls back to [run] on a miss.
  lookup : Epoch → Call → Table → Result
  lookup now q t with find now q t
  ... | just v = v
  ... | nothing = run now q

  search-agrees : ∀ {e} q (entries : List (Entry e)) v →
    search q entries ≡ just v → run e q ≡ v
  search-agrees q (saved key w done ∷ rest) v found with match q key
  search-agrees q (saved key w done ∷ rest) .w refl | just refl = done
  ... | nothing = search-agrees q rest v found

  find-agrees : ∀ now q t v → find now q t ≡ just v → run now q ≡ v
  find-agrees now q (table e entries) v found with same-epoch e now
  find-agrees now q (table e entries) v found | just refl =
    search-agrees q entries v found
  find-agrees now q (table e entries) v () | nothing

  agrees : ∀ now q t → lookup now q t ≡ run now q
  agrees now q t with find now q t in found
  ... | just v = sym (find-agrees now q t v found)
  ... | nothing = refl

  -- [start] is the count when the evaluation began and [now] when it
  -- completed with [v]. A different count leaves the table unchanged. A
  -- table from another count is replaced by an empty one first.
  save : (start now : Epoch) (q : Call) (v : Result) → run now q ≡ v →
    Table → Table
  save start now q v done t with same-epoch start now
  save start now q v done (table e entries) | just _ with same-epoch e now
  ... | just refl = table e (saved q v done ∷ entries)
  ... | nothing = table now (saved q v done ∷ [])
  save start now q v done t | nothing = t
