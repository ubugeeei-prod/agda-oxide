{-# OPTIONS --safe --without-K #-}

module metas where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

module InferredLargeDomains where
  open import Agda.Primitive using (Level; lsuc; Setω)

  record Carrier (l : Level) : Set (lsuc l) where
    field A : Set l

  record Witness (r : (l : Level) → Carrier l) : Set where

  at-level : ∀ {l r} → Witness r → Carrier l
  at-level {l} {r} _ = r l

  at-level-β : ∀ {l r} (w : Witness r) → at-level {l} w ≡ r l
  at-level-β w = refl

  record Packed : Setω where
    field contents : (l : Level) → Set l

  pack : ∀ t → Packed
  pack t = record { contents = t }

  pack-β : ∀ (t : (l : Level) → Set l) l → Packed.contents (pack t) l ≡ t l
  pack-β t l = refl

module NominalEnum where
  data Kind : Set where first second : Kind
  data Flag : Set where on off : Flag

  data Selected : Set where selected : Selected
  data Unselected : Set where unselected : Unselected

  Pick : Flag → Set
  Pick on = Selected
  Pick off = Unselected

  data Front (A : Set) : Set where front : Front A
  data Back (A : Set) : Set where back : Back A

  Shape : Kind → Set → Set
  Shape first A = Front A
  Shape second A = Back A

  make : {k : Kind} {f : Flag} → Shape k (Pick f)
  make {first} = front
  make {second} = back

  inferred-front : Front Selected
  inferred-front = make

  inferred-back : Back Unselected
  inferred-back = make

  known-front : inferred-front ≡ make {first} {on}
  known-front = refl

  known-back : inferred-back ≡ make {second} {off}
  known-back = refl

module ZeroIndex where
  data Fin : ℕ → Set where
    fzero : ∀ {n} → Fin (suc n)
    fsuc : ∀ {n} → Fin n → Fin (suc n)

  rank : ∀ {n} → Fin n → ℕ
  rank fzero = zero
  rank (fsuc i) = suc (rank i)

  infer-index : ∀ n → (∀ {i j : Fin (suc n)} → rank i ≡ rank j → ℕ) → ℕ
  infer-index n prove = prove {fzero} refl

  inferred-zero : infer-index 4 (λ {i} {j} _ → rank j) ≡ 0
  inferred-zero = refl

module ConstantFamily where
  Pair : Set
  Pair = Σ ℕ (λ _ → ℕ)

  uncurry : {C : Pair → Set} → ((x y : ℕ) → C (x , y)) → (p : Pair) → C p
  uncurry f (x , y) = f x y

  -- The result family can be Nat for every pair.
  pair-sum : (x y : ℕ) → uncurry _+_ (x , y) ≡ x + y
  pair-sum x y = refl

module IrrelevantEvidence where
  data Evidence : ℕ → Set where
    step : (n : ℕ) → Evidence (suc n)

  probe : (n : ℕ) → .(Evidence n) → ℕ
  probe zero _ = zero
  probe (suc n) _ = n

  inherit : (n : ℕ) (witness : Evidence n) → probe n _ ≡ probe n witness
  inherit n witness = refl

  insensitive : (n : ℕ) (left right : Evidence n) → probe n left ≡ probe n right
  insensitive n left right = refl

  reduction : probe 4 (step 3) ≡ 3
  reduction = refl

module RecursiveResult where
  data Index : ℕ → Set where
    first : ∀ {n} → Index (suc n)
    next : ∀ {n} → Index n → Index (suc n)

  rank : ∀ {n} → Index n → ℕ
  rank first = zero
  rank (next i) = suc (rank i)

  embed : ∀ {n} {i : Index (suc n)} → Index (rank i) → Index n
  embed {n = suc n} {i = next i} first = first
  embed {n = suc n} {i = next i} (next j) = next (embed j)

  embed-next : ∀ {n} (i : Index n) → Index (suc (rank i)) → Index n
  embed-next i j = embed j

  reduction : embed-next (next (first {n = zero})) first ≡ first
  reduction = refl

-- A function type (x : A) → B lives in the least universe above those of A
-- and B. When an implicit argument is solved, the universe of its solution
-- must fit the universe its position demands; these are the order facts used.

infix 4 _≤_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

infixl 6 _⊔_

_⊔_ : ℕ → ℕ → ℕ
zero ⊔ n = n
suc m ⊔ zero = suc m
suc m ⊔ suc n = suc (m ⊔ n)

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

-- The sort of a function type is above the sort of its domain …
domain≤ : ∀ m n → m ≤ m ⊔ n
domain≤ zero n = z≤n
domain≤ (suc m) zero = ≤-refl (suc m)
domain≤ (suc m) (suc n) = s≤s (domain≤ m n)

-- … and above the sort of its codomain …
codomain≤ : ∀ m n → n ≤ m ⊔ n
codomain≤ zero n = ≤-refl n
codomain≤ (suc m) zero = z≤n
codomain≤ (suc m) (suc n) = s≤s (codomain≤ m n)

-- … and it is the least such sort.
⊔-least : ∀ {m n k} → m ≤ k → n ≤ k → m ⊔ n ≤ k
⊔-least z≤n q = q
⊔-least (s≤s p) z≤n = s≤s p
⊔-least (s≤s p) (s≤s q) = s≤s (⊔-least p q)

-- A level that is its own least upper bound with another is above it: the
-- test used when a constructor must fit in its datatype's universe.
⊔-absorb⇒≤ : ∀ m n → m ⊔ n ≡ n → m ≤ n
⊔-absorb⇒≤ zero n p = z≤n
⊔-absorb⇒≤ (suc m) (suc n) p = s≤s (⊔-absorb⇒≤ m n (suc-injective p))
  where
  suc-injective : ∀ {a b} → suc a ≡ suc b → a ≡ b
  suc-injective refl = refl

≤⇒⊔-absorb : ∀ {m n} → m ≤ n → m ⊔ n ≡ n
≤⇒⊔-absorb z≤n = refl
≤⇒⊔-absorb (s≤s p) rewrite ≤⇒⊔-absorb p = refl

-- A metavariable whose type is a record with eta-equality is replaced by the
-- record's constructor applied to metavariables for the fields. Nothing is
-- guessed by that: every value of the record has this form.

record Unit : Set where
  constructor unit

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

open _×_ using (fst; snd)

-- A record without fields has one value, so the metavariable is solved,
unit-unique : (x : Unit) → x ≡ unit
unit-unique x = refl

-- through records of such records as well,
units-unique : (x : Unit × (Unit × Unit)) → x ≡ (unit , (unit , unit))
units-unique x = refl

-- and for any other record the expansion loses no solution.
expand : ∀ {A B : Set} (x : A × B) → x ≡ (fst x , snd x)
expand x = refl

-- A function into a singleton is known pointwise, so the checker can
-- synthesize the lambda for an omitted term.
unit-function : ℕ → Unit × Unit
unit-function = _

unit-function-β : (n : ℕ) → unit-function n ≡ (unit , unit)
unit-function-β n = refl

-- Levels with variables, and the obligations themselves, are covered by the
-- executable cases.

------------------------------------------------------------------------
-- Decision 0844. After the fresh-variable check, assign the candidate
-- and check the two endpoints of each retained path application.
module PathAssignment where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)

  -- After forcing the spines to bare rigid variables, collect levels
  -- from the outer application inward. The final level bounds all
  -- ordinary arguments of the original metavariable.
  module Levels where
    open import Agda.Builtin.Nat using (_==_; _<_)

    older : ℕ → List ℕ → Bool
    older n [] = true
    older n (k ∷ ks) with k < n
    ... | true = older n ks
    ... | false = false

    check : ℕ → List ℕ → List ℕ → Bool
    check n [] args = older n args
    check zero (_ ∷ is) args = false
    check (suc n) (i ∷ is) args with i == n
    ... | true = check n is args
    ... | false = false

    data Older (n : ℕ) : List ℕ → Set where
      none : Older n []
      more : ∀ {k ks} → (k < n) ≡ true → Older n ks → Older n (k ∷ ks)

    data Consecutive (args : List ℕ) : ℕ → List ℕ → Set where
      base : ∀ {n} → Older n args → Consecutive args n []
      outer : ∀ {n is} → Consecutive args n is → Consecutive args (suc n) (n ∷ is)

    equal : ∀ i n → (i == n) ≡ true → i ≡ n
    equal zero zero h = refl
    equal (suc i) (suc n) h rewrite equal i n h = refl

    older-sound : ∀ n args → older n args ≡ true → Older n args
    older-sound n [] h = none
    older-sound n (k ∷ ks) h with k < n in lt
    ... | true = more lt (older-sound n ks h)

    sound : ∀ n is args → check n is args ≡ true → Consecutive args n is
    sound n [] args h = base (older-sound n args h)
    sound (suc n) (i ∷ is) args h with i == n in eq
    ... | true rewrite equal i n eq = outer (sound n is args h)

    same : ∀ n → (n == n) ≡ true
    same zero = refl
    same (suc n) = same n

    older-complete : ∀ {n args} → Older n args → older n args ≡ true
    older-complete none = refl
    older-complete (more lt rest) rewrite lt = older-complete rest

    complete : ∀ {args n is} → Consecutive args n is → check n is args ≡ true
    complete (base h) = older-complete h
    complete (outer {n} h) rewrite same n = complete h

    fresh-square : check 3 (2 ∷ 1 ∷ []) (0 ∷ []) ≡ true
    fresh-square = refl

    gap : check 3 (2 ∷ 0 ∷ []) [] ≡ false
    gap = refl

    captured : check 3 (2 ∷ 1 ∷ []) (1 ∷ []) ≡ false
    captured = refl

  data Check (Face : Set) : Set where
    assign : Check Face
    endpoint : Face → Check Face

  -- Collection sees the outermost application first. Prepending each
  -- dimension puts the innermost path first, with i0 before i1.
  collect : ∀ {F} → List (F × F) → List (Check F) → List (Check F)
  collect [] tail = tail
  collect ((l , r) ∷ ds) tail = collect ds (endpoint l ∷ endpoint r ∷ tail)

  plan : ∀ {F} → List (F × F) → List (Check F)
  plan ds = assign ∷ collect ds []

  -- Follow a dimension through reversal, preserving its pair of checks.
  data Dimension {F : Set} (l r : F) : List (F × F) → Set where
    here : ∀ {ds} → Dimension l r ((l , r) ∷ ds)
    there : ∀ {d ds} → Dimension l r ds → Dimension l r (d ∷ ds)

  data Adjacent {F : Set} (l r : F) : List (Check F) → Set where
    both : ∀ {cs} → Adjacent l r (endpoint l ∷ endpoint r ∷ cs)
    later : ∀ {c cs} → Adjacent l r cs → Adjacent l r (c ∷ cs)

  preserve : ∀ {F} {l r : F} ds {cs} → Adjacent l r cs → Adjacent l r (collect ds cs)
  preserve [] p = p
  preserve ((x , y) ∷ ds) p = preserve ds (later (later p))

  paired : ∀ {F} {l r : F} {ds} cs → Dimension l r ds → Adjacent l r (collect ds cs)
  paired {ds = _ ∷ ds} cs here = preserve ds both
  paired {ds = (x , y) ∷ ds} cs (there p) = paired (endpoint x ∷ endpoint y ∷ cs) p

  data Status : Set where
    fits waits different : Status

  -- S is the rollback-sensitive part of the solver state. Each check
  -- may update it, even on failure. Its undo operation has access to
  -- the old state, as a saved trail entry does. Work spent is outside S.
  module Trial (S F : Set)
    (inspect : S → Check F → Status)
    (write : S → Check F → S)
    (undo : S → Check F → S → S)
    (restore : ∀ s c → undo s c (write s c) ≡ s) where

    -- Undo the current check only after undoing the checks that followed.
    finish : S → Check F → Status × S → Status × S
    finish s c (fits , t) = fits , t
    finish s c (waits , t) = waits , undo s c t
    finish s c (different , t) = different , undo s c t

    -- A postponed equation prevents a commit. The later checks still
    -- run, so a subsequent mismatch takes precedence over postponement.
    final : Bool → Status
    final false = fits
    final true = waits

    run : Bool → S → List (Check F) → Status × S
    run pending s [] = final pending , s
    run pending s (c ∷ cs) with inspect s c
    ... | fits = finish s c (run pending (write s c) cs)
    ... | waits = finish s c (run true (write s c) cs)
    ... | different = different , undo s c (write s c)

    -- A successful trace checks each face in the state left by its
    -- predecessors. In particular it includes all inferred endpoints.
    data Verified (s : S) : List (Check F) → S → Set where
      done : Verified s [] s
      next : ∀ {c cs t} → inspect s c ≡ fits → Verified (write s c) cs t →
        Verified s (c ∷ cs) t

    data Outcome (pending : Bool) (s : S) (cs : List (Check F)) : Status × S → Set where
      committed : ∀ {t} → pending ≡ false → Verified s cs t → Outcome pending s cs (fits , t)
      blocked : Outcome pending s cs (waits , s)
      rejected : Outcome pending s cs (different , s)

    sound : ∀ p s cs → Outcome p s cs (run p s cs)
    sound false s [] = committed refl done
    sound true s [] = blocked
    sound p s (c ∷ cs) with inspect s c in status
    ... | different rewrite restore s c = rejected
    ... | fits with run p (write s c) cs | sound p (write s c) cs
    ...   | _ | committed clear trace = committed clear (next status trace)
    ...   | _ | blocked rewrite restore s c = blocked
    ...   | _ | rejected rewrite restore s c = rejected
    sound p s (c ∷ cs) | waits with run true (write s c) cs | sound true (write s c) cs
    ...   | _ | committed () _
    ...   | _ | blocked rewrite restore s c = blocked
    ...   | _ | rejected rewrite restore s c = rejected

    complete : ∀ {s cs t} → Verified s cs t → run false s cs ≡ (fits , t)
    complete done = refl
    complete (next ok trace) rewrite ok | complete trace = refl

    trial : S → List (F × F) → Status × S
    trial s ds = run false s (plan ds)

    verified : ∀ s ds t → trial s ds ≡ (fits , t) → Verified s (plan ds) t
    verified s ds t eq with run false s (plan ds) | sound false s (plan ds)
    ... | _ | committed clear trace with eq
    ...   | refl = trace

    CheckedPair : F → F → Set
    CheckedPair l r = Σ S (λ u →
      (inspect u (endpoint l) ≡ fits) × (inspect (write u (endpoint l)) (endpoint r) ≡ fits))

    checked-pair : ∀ {s cs t l r} → Verified s cs t → Adjacent l r cs → CheckedPair l r
    checked-pair {s} (next left (next right rest)) both = s , (left , right)
    checked-pair (next ok rest) (later pair) = checked-pair rest pair

    -- Every dimension of a committed trial checked i0 and then i1,
    -- with the solution of i0 visible when comparing i1.
    all-faces : ∀ s ds t {l r} → trial s ds ≡ (fits , t) → Dimension l r ds → CheckedPair l r
    all-faces s ds t eq dim =
      checked-pair (verified s ds t eq) (later (paired [] dim))

    -- Neither a mismatch nor a deferred equation can leave a candidate
    -- or an earlier endpoint assignment visible to the caller.
    mismatch-restores : ∀ s ds t → trial s ds ≡ (different , t) → t ≡ s
    mismatch-restores s ds t eq with run false s (plan ds) | sound false s (plan ds)
    ... | _ | rejected with eq
    ...   | refl = refl

    waiting-restores : ∀ s ds t → trial s ds ≡ (waits , t) → t ≡ s
    waiting-restores s ds t eq with run false s (plan ds) | sound false s (plan ds)
    ... | _ | blocked with eq
    ...   | refl = refl

  -- A concrete store keeps each tentative write newest first. Every
  -- check writes, including a failing one. Undo pops one entry and
  -- does not read the saved state.
  module Square where
    data Edge : Set where i0 i1 j0 j1 : Edge

    Store : Set
    Store = List (Check Edge)

    write : Store → Check Edge → Store
    write s c = c ∷ s

    undo : Store → Check Edge → Store → Store
    undo _ _ [] = []
    undo _ _ (_ ∷ s) = s

    restore : ∀ s c → undo s c (write s c) ≡ s
    restore s c = refl

    inspect : Status → Status → Status → Status → Store → Check Edge → Status
    inspect a b c d s assign = fits
    inspect a b c d s (endpoint i0) = a
    inspect a b c d s (endpoint i1) = b
    inspect a b c d s (endpoint j0) = c
    inspect a b c d s (endpoint j1) = d

    -- For ?s i j the outer application is j and the inner one is i.
    square : Status → Status → Status → Status → Store → Status × Store
    square a b c d s =
      Trial.trial Store Edge (inspect a b c d) write undo restore s
        ((j0 , j1) ∷ (i0 , i1) ∷ [])

    order : ∀ s → square fits fits fits fits s ≡
      (fits , (endpoint j1 ∷ endpoint j0 ∷ endpoint i1 ∷ endpoint i0 ∷ assign ∷ s))
    order s = refl

    -- Checking only the first pair would commit both of these squares.
    wrong-j0 : ∀ s → square fits fits different fits s ≡ (different , s)
    wrong-j0 s = refl

    wrong-j1 : ∀ s → square fits fits fits different s ≡ (different , s)
    wrong-j1 s = refl

    postponed : ∀ s → square fits waits fits fits s ≡ (waits , s)
    postponed s = refl

    later-mismatch : ∀ s → square fits waits fits different s ≡ (different , s)
    later-mismatch s = refl
