{-# OPTIONS --safe --without-K #-}

module metas_solutions where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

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

-- The result of a unary function can be expanded before composing it.
-- Its second component keeps the type indexed by the first component.
expand-composite : ∀ {X A C : Set} {B : A → Set}
                   (f : Σ A B → C) (g : X → Σ A B)
                 → (λ x → f (g x))
                 ≡ (λ x → f (Σ.fst (g x) , Σ.snd (g x)))
expand-composite f g = refl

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

-- An obligation covers a hole only if forcing its solution exposes that
-- hole. In the fragment below each application supplies one argument
-- and each lambda or clause binder consumes one. At a constructor, or
-- at a binder with no argument left, the index can ignore the tail.
module Coverage where
  data Head : Set where
    rigid : Head
    hole : ℕ → Head

  data Code : Set where
    unknown : Head → Code
    construct : Code
    supply : Code → Code
    bind : Code → Code

  expose : Code → ℕ → Head
  expose (unknown h) n = h
  expose construct n = rigid
  expose (supply c) n = expose c (suc n)
  expose (bind c) zero = rigid
  expose (bind c) (suc n) = expose c n

  data Skip : Code → ℕ → Set where
    made : ∀ {n} → Skip construct n
    waiting : ∀ {c} → Skip (bind c) zero
    pushed : ∀ {c n} → Skip c (suc n) → Skip (supply c) n
    consumed : ∀ {c n} → Skip c n → Skip (bind c) (suc n)

  no-hole : ∀ {c n} → Skip c n → expose c n ≡ rigid
  no-hole made = refl
  no-hole waiting = refl
  no-hole (pushed p) = no-hole p
  no-hole (consumed p) = no-hole p
