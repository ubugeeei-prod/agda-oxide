{-# OPTIONS --safe --without-K #-}

module instances_trials where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)

-- Agda's overlap resolution inserts the candidates one at a time
-- (`resolveInstanceOverlap` in Agda 2.8.0's InstanceArguments.hs, and
-- `resolve_overlap` in `instances_trials.ml`). `overlaps n o` is
-- `doesCandidateOverlap n o`: n is strictly more specific than o, and n is
-- overlapping or o is overlappable. The state keeps surviving candidates
-- and guards, which are dropped candidates that can still knock out later
-- ones. `insert-new` follows `insertNew` case by case, including its
-- condition for keeping a dropped candidate as a guard.
--
-- `resolve-exact` proves that, when `overlaps` is irreflexive and
-- transitive, a candidate survives exactly when it is in the table and no
-- candidate of the table overlaps it, the rule of `InstanceChoice` with every
-- candidate fitting. `resolve-order` concludes that tables with the same
-- members then have survivors with the same members. `OverlapExamples` shows
-- that without transitivity the survivors depend on the order.
--
-- The model omits the incoherent and record-field shortcuts, the final
-- `sinkIncoherent` step, and how specificity is decided. It is a
-- specification proof about this transcription of Agda's procedure, not a
-- proof about Agda or `instances.ml`.
module OverlapInsertion
  {Cand : Set}
  (overlaps : Cand → Cand → Bool)
  (overlapping : Cand → Bool)
  where
  data Empty : Set where

  absurd : {A : Set} → Empty → A
  absurd ()

  infixr 4 _,_
  record Σ (A : Set) (B : A → Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B fst

  infixr 2 _×_
  _×_ : Set → Set → Set
  A × B = Σ A (λ _ → B)

  infixr 1 _⊎_
  data _⊎_ (A B : Set) : Set where
    left : A → A ⊎ B
    right : B → A ⊎ B

  infix 4 _∈_
  data _∈_ (x : Cand) : List Cand → Set where
    here : ∀ {xs} → x ∈ (x ∷ xs)
    there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

  _&&_ : Bool → Bool → Bool
  true && b = b
  false && _ = false

  _||_ : Bool → Bool → Bool
  true || _ = true
  false || b = b

  not : Bool → Bool
  not true = false
  not false = true

  any : (Cand → Bool) → List Cand → Bool
  any f [] = false
  any f (x ∷ xs) = f x || any f xs

  filter : (Cand → Bool) → List Cand → List Cand
  filter p [] = []
  filter p (c ∷ cs) = keep (p c) c (filter p cs)
    where
      keep : Bool → Cand → List Cand → List Cand
      keep true c rest = c ∷ rest
      keep false c rest = rest

  record State : Set where
    constructor state
    field
      items : List Cand
      guards : List Cand
  open State using (items; guards)

  -- `newold`: the new candidate overlaps the old one, which is dropped.
  -- Unless the new candidate is not overlapping and the old one is, the
  -- old one becomes a guard.
  retire : Bool → Cand → State → State
  retire true old s = s
  retire false old (state is gs) = state is (old ∷ gs)

  -- `oldnew`: the old candidate overlaps the new one. Unless the new
  -- candidate is overlapping and the old one is not, insertion stops. In
  -- that case the new candidate becomes a guard and knocks out the old
  -- candidates it overlaps.
  dropped : Bool → List Cand → Cand → List Cand → State
  dropped true gs new olds = state olds gs
  dropped false gs new olds = state (filter (λ x → not (overlaps new x)) olds) (new ∷ gs)

  step : Bool → Bool → List Cand → Cand → Cand → List Cand → State → State
  step true _ gs new old olds rest = retire (not (overlapping new) && overlapping old) old rest
  step false true gs new old olds rest =
    dropped (overlapping old || not (overlapping new)) gs new (old ∷ olds)
  step false false gs new old olds (state is gs′) = state (old ∷ is) gs′

  insert-new : List Cand → Cand → List Cand → State
  insert-new gs new [] = state (new ∷ []) gs
  insert-new gs new (old ∷ olds) =
    step (overlaps new old) (overlaps old new) gs new old olds (insert-new gs new olds)

  admit : Bool → Cand → State → State
  admit true new s = s
  admit false new (state is gs) = insert-new gs new is

  insert : Cand → State → State
  insert new s = admit (any (λ g → overlaps g new) (guards s)) new s

  run : List Cand → State
  run [] = state [] []
  run (c ∷ cs) = insert c (run cs)

  resolve : List Cand → List Cand
  resolve cs = items (run cs)

  -- Boolean and list facts.
  split : {A : Set} (b : Bool) → (b ≡ true → A) → (b ≡ false → A) → A
  split true t f = t refl
  split false t f = f refl

  clash : ∀ {A : Set} {a : Bool} → a ≡ true → a ≡ false → A
  clash refl ()

  any-true : ∀ f xs → any f xs ≡ true → Σ Cand (λ x → x ∈ xs × f x ≡ true)
  any-true f [] ()
  any-true f (x ∷ xs) p = split (f x) (λ q → x , here , q) (λ q → go q p)
    where
      go : f x ≡ false → (f x || any f xs) ≡ true → Σ Cand (λ y → y ∈ (x ∷ xs) × f y ≡ true)
      go q p′ with f x
      go () _ | true
      ... | false with any-true f xs p′
      ...   | y , m , r = y , there m , r

  any-false : ∀ f xs → any f xs ≡ false → ∀ {x} → x ∈ xs → f x ≡ false
  any-false f (x ∷ xs) p here with f x
  any-false f (x ∷ xs) () here | true
  ... | false = refl
  any-false f (y ∷ xs) p (there m) with f y
  any-false f (y ∷ xs) () (there m) | true
  ... | false = any-false f xs p m

  not-false : ∀ {a} → not a ≡ true → a ≡ false
  not-false {false} _ = refl
  not-false {true} ()

  filter-sound : ∀ p xs {x} → x ∈ filter p xs → x ∈ xs × p x ≡ true
  filter-sound p (c ∷ cs) m with p c in eq
  filter-sound p (c ∷ cs) here | true = here , eq
  filter-sound p (c ∷ cs) (there m) | true with filter-sound p cs m
  ... | n , q = there n , q
  filter-sound p (c ∷ cs) m | false with filter-sound p cs m
  ... | n , q = there n , q

  filter-complete : ∀ p xs {x} → x ∈ xs → p x ≡ true → x ∈ filter p xs
  filter-complete p (c ∷ cs) here q with p c
  filter-complete p (c ∷ cs) here () | false
  ... | true = here
  filter-complete p (c ∷ cs) (there m) q with p c
  ... | true = there (filter-complete p cs m q)
  ... | false = filter-complete p cs m q

  -- The specification: no candidate of the table overlaps x.
  Top : List Cand → Cand → Set
  Top table x = ∀ {y} → y ∈ table → overlaps y x ≡ false

  Survives : List Cand → Cand → Set
  Survives table x = x ∈ table × Top table x

  module Exact
    (irreflexive : ∀ x → overlaps x x ≡ false)
    (transitive : ∀ x y z → overlaps x y ≡ true → overlaps y z ≡ true → overlaps x z ≡ true)
    where
    -- Above y: y itself, or a candidate that overlaps it.
    Above : Cand → Cand → Set
    Above m y = (m ≡ y) ⊎ (overlaps m y ≡ true)

    above-trans : ∀ {m z y} → overlaps m z ≡ true → Above z y → overlaps m y ≡ true
    above-trans p (left refl) = p
    above-trans {m} {z} {y} p (right q) = transitive m z y p q

    -- Every candidate of a finite table lies below a top candidate.
    Dominated : List Cand → Cand → Set
    Dominated table y = Σ Cand (λ m → m ∈ table × Top table m × Above m y)

    top-cons : ∀ {z zs m} → Top zs m → overlaps z m ≡ false → Top (z ∷ zs) m
    top-cons t q here = q
    top-cons t q (there n) = t n

    -- z is overlapped by nothing in z ∷ zs, or by a top candidate of zs
    -- that z does not overlap.
    raise : ∀ z zs → (∀ {y} → y ∈ zs → Dominated zs y) → Dominated (z ∷ zs) z
    raise z zs ih = split (any (λ w → overlaps w z) zs) beaten free
      where
        free : any (λ w → overlaps w z) zs ≡ false → Dominated (z ∷ zs) z
        free q = z , here , top-cons (any-false _ zs q) (irreflexive z) , left refl

        beaten : any (λ w → overlaps w z) zs ≡ true → Dominated (z ∷ zs) z
        beaten q with any-true _ zs q
        ... | w , m , wz with ih m
        ...   | t , mt , top , above =
          t , there mt , top-cons top (split (overlaps z t) cycle (λ r → r)) ,
            right (above-trans′ above wz)
          where
            above-trans′ : Above t w → overlaps w z ≡ true → overlaps t z ≡ true
            above-trans′ (left refl) wz′ = wz′
            above-trans′ (right tw) wz′ = transitive t w z tw wz′

            cycle : overlaps z t ≡ true → overlaps z t ≡ false
            cycle zt = clash (transitive z t z zt (above-trans′ above wz)) (irreflexive z)

    dominated : ∀ table {y} → y ∈ table → Dominated table y
    dominated (z ∷ zs) here = raise z zs (dominated zs)
    dominated (z ∷ zs) {y} (there m) with dominated zs m
    ... | t , mt , top , above =
      split (overlaps z t) beaten (λ q → t , there mt , top-cons top q , above)
      where
        beaten : overlaps z t ≡ true → Dominated (z ∷ zs) y
        beaten zt with raise z zs (dominated zs)
        ... | t′ , mt′ , top′ , above′ = t′ , mt′ , top′ , right (chain above′)
          where
            zy : overlaps z y ≡ true
            zy = above-trans zt above

            chain : Above t′ z → overlaps t′ y ≡ true
            chain (left refl) = zy
            chain (right t′z) = transitive t′ z y t′z zy

    -- A top candidate does not overlap new when nothing in the table does.
    nothing-above : ∀ table new → (∀ {m} → m ∈ table → Top table m → overlaps m new ≡ false) →
      Top table new
    nothing-above table new tops {y} m = split (overlaps y new) bad (λ q → q)
      where
        bad : overlaps y new ≡ true → overlaps y new ≡ false
        bad yn with dominated table m
        ... | t , mt , top , above = clash (above-trans′ above) (tops mt top)
          where
            above-trans′ : Above t y → overlaps t new ≡ true
            above-trans′ (left refl) = yn
            above-trans′ (right ty) = transitive t y new ty yn

    -- `insert-new` against old candidates that are all top candidates of S.
    module Walk (S : List Cand) where
      AllTop : List Cand → Set
      AllTop os = ∀ {o} → o ∈ os → o ∈ S × Top S o

      NoneAbove : List Cand → Cand → Set
      NoneAbove os new = ∀ {o} → o ∈ os → overlaps o new ≡ false

      -- An old candidate that overlaps new overlaps everything new does,
      -- so new overlaps no top candidate.
      shadowed : ∀ {os old new} → AllTop os → old ∈ os → overlaps old new ≡ true →
        ∀ {x} → x ∈ os → overlaps new x ≡ false
      shadowed {old = old} {new} tops mo on {x} mx =
        split (overlaps new x) (λ nx → clash (transitive old new x on nx)
          (Σ.snd (tops mx) (Σ.fst (tops mo)))) (λ q → q)

      Result : List Cand → Cand → Cand → Set
      Result os new x = (x ∈ os × overlaps new x ≡ false) ⊎ ((x ≡ new) × NoneAbove os new)

      walk-sound : ∀ gs new os → AllTop os → ∀ {x} → x ∈ items (insert-new gs new os) → Result os new x
      walk-sound gs new [] _ here = right (refl , λ ())
      walk-sound gs new (old ∷ olds) tops m
        with overlaps new old in no | overlaps old new in on
      ... | true | _ = retire-sound (not (overlapping new) && overlapping old)
              (walk-sound gs new olds (λ n → tops (there n))) m
        where
          retire-sound : ∀ b {x} → (∀ {x} → x ∈ items (insert-new gs new olds) → Result olds new x) →
            x ∈ items (retire b old (insert-new gs new olds)) → Result (old ∷ olds) new x
          retire-sound b {x} ih m′ = lift (retire-items b m′)
            where
              retire-items : ∀ b → x ∈ items (retire b old (insert-new gs new olds)) →
                x ∈ items (insert-new gs new olds)
              retire-items true m″ = m″
              retire-items false m″ with insert-new gs new olds
              ... | state _ _ = m″

              lift : x ∈ items (insert-new gs new olds) → Result (old ∷ olds) new x
              lift m″ with ih m″
              ... | left (mx , q) = left (there mx , q)
              ... | right (refl , none) = right (refl , λ { here → old-new ; (there n) → none n })
                where
                  old-new : overlaps old new ≡ false
                  old-new = split (overlaps old new)
                    (λ r → clash (transitive new old new no r) (irreflexive new)) (λ r → r)
      ... | false | true = dropped-sound (overlapping old || not (overlapping new)) m
        where
          dropped-sound : ∀ b {x} → x ∈ items (dropped b gs new (old ∷ olds)) → Result (old ∷ olds) new x
          dropped-sound true mx = left (mx , shadowed tops here on mx)
          dropped-sound false mx with filter-sound (λ y → not (overlaps new y)) (old ∷ olds) mx
          ... | mx′ , q = left (mx′ , not-false q)
      ... | false | false = neither (insert-new gs new olds)
              (walk-sound gs new olds (λ n → tops (there n))) m
        where
          neither : ∀ s {x} → (∀ {x} → x ∈ items s → Result olds new x) →
            x ∈ items (step false false gs new old olds s) → Result (old ∷ olds) new x
          neither (state is gs′) ih here = left (here , no)
          neither (state is gs′) ih (there mx) with ih mx
          ... | left (my , q) = left (there my , q)
          ... | right (refl , none) = right (refl , λ { here → on ; (there n) → none n })

      walk-keeps : ∀ gs new os → AllTop os → ∀ {x} → x ∈ os → overlaps new x ≡ false →
        x ∈ items (insert-new gs new os)
      walk-keeps gs new (old ∷ olds) tops mx q
        with overlaps new old in no | overlaps old new in on
      walk-keeps gs new (old ∷ olds) tops here q | true | _ = clash no q
      walk-keeps gs new (old ∷ olds) tops (there mx) q | true | _ =
        retire-keeps (not (overlapping new) && overlapping old) (insert-new gs new olds)
          (walk-keeps gs new olds (λ n → tops (there n)) mx q)
        where
          retire-keeps : ∀ b s {x} → x ∈ items s → x ∈ items (retire b old s)
          retire-keeps true s m = m
          retire-keeps false (state _ _) m = m
      ... | false | true = dropped-keeps (overlapping old || not (overlapping new))
        where
          dropped-keeps : ∀ b → _ ∈ items (dropped b gs new (old ∷ olds))
          dropped-keeps true = mx
          dropped-keeps false = filter-complete (λ y → not (overlaps new y)) (old ∷ olds) mx (not-true q)
            where
              not-true : ∀ {a} → a ≡ false → not a ≡ true
              not-true refl = refl
      ... | false | false = neither (insert-new gs new olds) mx
          (λ m → walk-keeps gs new olds (λ n → tops (there n)) m q)
        where
          neither : ∀ s {x} → x ∈ (old ∷ olds) → (x ∈ olds → x ∈ items s) →
            x ∈ items (step false false gs new old olds s)
          neither (state _ _) here _ = here
          neither (state _ _) (there m) k = there (k m)

      walk-adds : ∀ gs new os → NoneAbove os new → new ∈ items (insert-new gs new os)
      walk-adds gs new [] _ = here
      walk-adds gs new (old ∷ olds) none
        with overlaps new old | overlaps old new in on
      ... | _ | true = clash on (none here)
      ... | true | false =
        retire-keeps (not (overlapping new) && overlapping old) (insert-new gs new olds)
          (walk-adds gs new olds (λ n → none (there n)))
        where
          retire-keeps : ∀ b s {x} → x ∈ items s → x ∈ items (retire b old s)
          retire-keeps true s m = m
          retire-keeps false (state _ _) m = m
      ... | false | false = neither (insert-new gs new olds) (walk-adds gs new olds (λ n → none (there n)))
        where
          neither : ∀ s → new ∈ items s → new ∈ items (step false false gs new old olds s)
          neither (state _ _) m = there m

      walk-guards : ∀ gs new os {g} → g ∈ guards (insert-new gs new os) →
        (g ∈ gs ⊎ g ∈ os) ⊎ (g ≡ new)
      walk-guards gs new [] m = left (left m)
      walk-guards gs new (old ∷ olds) m with overlaps new old | overlaps old new
      ... | true | _ = retire-guards (not (overlapping new) && overlapping old) (insert-new gs new olds)
          (walk-guards gs new olds) m
        where
          widen : ∀ {g} → (g ∈ gs ⊎ g ∈ olds) ⊎ (g ≡ new) → (g ∈ gs ⊎ g ∈ (old ∷ olds)) ⊎ (g ≡ new)
          widen (left (left n)) = left (left n)
          widen (left (right n)) = left (right (there n))
          widen (right e) = right e

          retire-guards : ∀ b s → (∀ {g} → g ∈ guards s → (g ∈ gs ⊎ g ∈ olds) ⊎ (g ≡ new)) →
            ∀ {g} → g ∈ guards (retire b old s) → (g ∈ gs ⊎ g ∈ (old ∷ olds)) ⊎ (g ≡ new)
          retire-guards true s ih m′ = widen (ih m′)
          retire-guards false (state _ _) ih here = left (right here)
          retire-guards false (state _ _) ih (there m′) = widen (ih m′)

      ... | false | true = dropped-guards (overlapping old || not (overlapping new)) m
        where
          dropped-guards : ∀ b {g} → g ∈ guards (dropped b gs new (old ∷ olds)) →
            (g ∈ gs ⊎ g ∈ (old ∷ olds)) ⊎ (g ≡ new)
          dropped-guards true m′ = left (left m′)
          dropped-guards false here = right refl
          dropped-guards false (there m′) = left (left m′)
      ... | false | false = neither (insert-new gs new olds) (walk-guards gs new olds) m
        where
          neither : ∀ s → (∀ {g} → g ∈ guards s → (g ∈ gs ⊎ g ∈ olds) ⊎ (g ≡ new)) →
            ∀ {g} → g ∈ guards (step false false gs new old olds s) →
            (g ∈ gs ⊎ g ∈ (old ∷ olds)) ⊎ (g ≡ new)
          neither (state _ _) ih m′ with ih m′
          ... | left (left n) = left (left n)
          ... | left (right n) = left (right (there n))
          ... | right e = right e

    -- The invariant of `run`: the surviving candidates are exactly the top
    -- candidates, and every guard comes from the table.
    record Invariant (S : List Cand) (s : State) : Set where
      field
        sound : ∀ {x} → x ∈ items s → Survives S x
        complete : ∀ {x} → Survives S x → x ∈ items s
        guarded : ∀ {g} → g ∈ guards s → g ∈ S
    open Invariant using (sound; complete; guarded)

    top-tail : ∀ {new S x} → Top (new ∷ S) x → Top S x
    top-tail t m = t (there m)

    top-extend : ∀ {new S x} → Top S x → overlaps new x ≡ false → Top (new ∷ S) x
    top-extend t q here = q
    top-extend t q (there m) = t m

    insert-invariant : ∀ new S s → Invariant S s → Invariant (new ∷ S) (insert new s)
    insert-invariant new S (state is gs) inv =
      split (any (λ g → overlaps g new) gs) blocked open′
      where
        open Walk S using (AllTop; walk-sound; walk-adds; walk-keeps; walk-guards)

        tops : AllTop is
        tops m = sound inv m

        blocked : any (λ g → overlaps g new) gs ≡ true → Invariant (new ∷ S) (insert new (state is gs))
        blocked q with any-true _ gs q
        ... | g , mg , gn = admitted
          where
            -- new overlaps no top candidate, since the guard g would too.
            spare : ∀ {x} → Top S x → overlaps new x ≡ false
            spare {x} t = split (overlaps new x)
              (λ nx → clash (transitive g new x gn nx) (t (guarded inv mg))) (λ r → r)

            inv′ : Invariant (new ∷ S) (state is gs)
            sound inv′ m with sound inv m
            ... | mx , t = there mx , top-extend t (spare t)
            complete inv′ (here , t) = clash gn (t (there (guarded inv mg)))
            complete inv′ (there mx , t) = complete inv (mx , top-tail t)
            guarded inv′ m = there (guarded inv m)

            admitted : Invariant (new ∷ S) (insert new (state is gs))
            admitted rewrite q = inv′

        open′ : any (λ g → overlaps g new) gs ≡ false → Invariant (new ∷ S) (insert new (state is gs))
        open′ q rewrite q = inv′
          where
            inv′ : Invariant (new ∷ S) (insert-new gs new is)
            sound inv′ m with walk-sound gs new is tops m
            ... | left (mx , nx) with sound inv mx
            ...   | mx′ , t = there mx′ , top-extend t nx
            sound inv′ m | right (refl , none) =
              here , top-extend
                (nothing-above S _ (λ mm t → none (complete inv (mm , t))))
                (irreflexive _)
            complete inv′ (here , t) =
              walk-adds gs new is (λ mo → t (there (Σ.fst (sound inv mo))))
            complete inv′ (there mx , t) =
              walk-keeps gs new is tops (complete inv (mx , top-tail t)) (t here)
            guarded inv′ m with walk-guards gs new is m
            ... | left (left n) = there (guarded inv n)
            ... | left (right n) = there (Σ.fst (sound inv n))
            ... | right refl = here

    run-invariant : ∀ cs → Invariant cs (run cs)
    run-invariant [] = record { sound = λ () ; complete = λ { (() , _) } ; guarded = λ () }
    run-invariant (c ∷ cs) = insert-invariant c cs (run cs) (run-invariant cs)

    -- A candidate survives Agda's procedure exactly when no candidate of
    -- the table overlaps it.
    resolve-sound : ∀ cs {x} → x ∈ resolve cs → Survives cs x
    resolve-sound cs = sound (run-invariant cs)

    resolve-complete : ∀ cs {x} → Survives cs x → x ∈ resolve cs
    resolve-complete cs = complete (run-invariant cs)

    -- Tables with the same members have survivors with the same members.
    resolve-order : ∀ cs ds → (∀ {x} → x ∈ cs → x ∈ ds) → (∀ {x} → x ∈ ds → x ∈ cs) →
      ∀ {x} → x ∈ resolve cs → x ∈ resolve ds
    resolve-order cs ds to from m with resolve-sound cs m
    ... | mx , t = resolve-complete ds (to mx , λ my → t (from my))

-- Without transitivity, Agda's procedure depends on the order. Candidate
-- 0 is the most specific and has no pragma, 1 is OVERLAPS, and 2 is the
-- most general and has no pragma. 0 overlaps 1 because 1 is overlappable,
-- and 1 overlaps 2 because 1 is overlapping, but 0 does not overlap 2. With
-- 2 first, 0 drops 1 without keeping it as a guard, so 2 survives and the
-- goal is ambiguous. In every other order 2 is dropped by 1 first.
module OverlapExamples where

  overlaps : ℕ → ℕ → Bool
  overlaps 0 1 = true
  overlaps 1 2 = true
  overlaps _ _ = false

  overlapping : ℕ → Bool
  overlapping 1 = true
  overlapping _ = false

  open OverlapInsertion overlaps overlapping using (resolve)

  _ : resolve (2 ∷ 0 ∷ 1 ∷ []) ≡ 0 ∷ 2 ∷ []
  _ = refl

  _ : resolve (0 ∷ 1 ∷ 2 ∷ []) ≡ 0 ∷ []
  _ = refl

  _ : resolve (2 ∷ 1 ∷ 0 ∷ []) ≡ 0 ∷ []
  _ = refl

-- A candidate for a function carrier must fit both component levels.
-- This model assumes that the sorts of the arguments have been read
-- correctly. It does not model elaboration or unification.
module CarrierLevels {L : Set} (_⊔_ : L → L → L) where
  record Fits (a b x y : L) : Set where
    constructor fits
    field
      domain : a ≡ x
      codomain : b ≡ y

  joined : ∀ {a b x y} → Fits a b x y → (a ⊔ b) ≡ (x ⊔ y)
  joined (fits refl refl) = refl

  shared : ∀ {a x y} → Fits a a x y → x ≡ y
  shared (fits refl refl) = refl

  specialise : ∀ {x y} → x ≡ y → Fits x x x y
  specialise refl = fits refl refl

module CarrierExample where
  _⊔_ : Bool → Bool → Bool
  false ⊔ y = y
  true ⊔ _ = true

  open CarrierLevels _⊔_ using (Fits; fits; shared)

  data Empty : Set where

  -- Comparing only the total universe would keep both candidates.
  same-join : (true ⊔ true) ≡ (false ⊔ true)
  same-join = refl

  general : Fits false true false true
  general = fits refl refl

  reject-shared : ∀ {a} → Fits a a false true → Empty
  reject-shared evidence with shared evidence
  ... | ()

-- A class may depend on the entire relation. Comparing at its function
-- type permits the pointwise wrapper without exchanging the endpoints.
module RelationEta {A : Set} (C : (A → A → Set) → Set) where
  pointwise : (A → A → Set) → A → A → Set
  pointwise R x y = R x y

  recover : (R : A → A → Set) → C (pointwise R) → C R
  recover R witness = witness

  unchanged : (R : A → A → Set) (w : C (pointwise R)) → recover R w ≡ w
  unchanged R w = refl

module RelationOrder where
  data Step : Bool → Bool → Set where
    advance : Step false true

  Witness : (Bool → Bool → Set) → Set
  Witness R = R false true

  open RelationEta Witness using (recover)

  forward : Witness Step
  forward = recover Step advance

  data Empty : Set where

  reverse-impossible : Witness (λ x y → Step y x) → Empty
  reverse-impossible ()

-- In this fragment a registered instance is indexed by its rigid
-- carrier key. An explicit witness can ignore this index by irrelevance.
module CarrierLookup where
  data Key : Set where
    sort arrow : Key

  carrier : Key → Set₁
  carrier sort  = Set
  carrier arrow = Set → Set

  record Class .(A : Set₁) : Set where
    field tag : Bool

  explicit : ∀ {a b} → Class (carrier a) → Class (carrier b)
  explicit evidence = evidence

  record Selected (a b : Key) : Set where
    field
      key : a ≡ b
      witness : Class (carrier a)

  supply : ∀ {a b} → Selected a b → Class (carrier b)
  supply {a} {b} selection = explicit {a} {b} (Selected.witness selection)

  data Empty : Set where

  no-sort : Selected sort arrow → Empty
  no-sort selection with Selected.key selection
  ... | ()

  no-arrow : Selected arrow sort → Empty
  no-arrow selection with Selected.key selection
  ... | ()

-- A trial prepends constraints to a saved queue. A successful retry
-- must solve that prefix at the very same assignment. The untouched
-- suffix still requires evidence at that assignment.
module TrialReplay (Store Goal : Set) (Holds : Store → Goal → Set) where
  infixr 5 _++_
  _++_ : List Goal → List Goal → List Goal
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  data Solved (s : Store) : List Goal → Set where
    done : Solved s []
    step : ∀ {g gs} → Holds s g → Solved s gs → Solved s (g ∷ gs)

  restore : ∀ {s t new saved} → s ≡ t → Solved t new → Solved s saved →
            Solved s (new ++ saved)
  restore refl done prior = prior
  restore refl (step proof rest) prior = step proof (restore refl rest prior)

  saved-required : ∀ {s saved} (new : List Goal) →
                   Solved s (new ++ saved) → Solved s saved
  saved-required [] evidence = evidence
  saved-required (_ ∷ new) (step _ evidence) = saved-required new evidence

  prefix-required : ∀ {s} (new saved : List Goal) →
                    Solved s (new ++ saved) → Solved s new
  prefix-required [] saved evidence = done
  prefix-required (_ ∷ new) saved (step proof rest) =
    step proof (prefix-required new saved rest)
