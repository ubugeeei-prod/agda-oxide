{-# OPTIONS --safe --without-K #-}

module positivity_graph where

open import Agda.Builtin.Equality using (_≡_; refl)
open import positivity_walk using (Occurrence; ∅; ⊕; ⊖; _∨_; _∙_)

------------------------------------------------------------------------
-- The six-element occurrence semiring
------------------------------------------------------------------------

-- `positivity_graph.ml` labels the edges of upstream's occurrence graph with
-- the six occurrences of `Agda.TypeChecking.Positivity.Occurrence`
-- (decision 0588). `plus` combines alternative walks and `times` the
-- edges of one walk. Both are written here clause for clause as in
-- `positivity_graph.ml`, whose OCaml patterns also match first to last. A
-- datatype is rejected when the sum over the non-empty walks from it back
-- to itself is at most `JustPos` in constructor order, upstream's
-- `o <= JustPos`, which `not_strictly_positive` decides.
--
-- This section proves, by evaluating every case, that `plus` and `times`
-- form a commutative semiring in which `plus` is idempotent, and that the
-- rule rejects exactly when some walk is bad: the sum of the walk labels
-- is bad exactly when one label is, and a walk without an `Unused` edge
-- is bad exactly when one of its edges is. The `Unused` edges are those
-- the graph omits. It also maps the six occurrences onto the three of the
-- model in `positivity_walk` (`collapse`) and shows that `plus` becomes `_∨_` and,
-- away from `Unused` positions, `times` becomes `_∙_`. These are
-- specification proofs about the semiring as written here, which mirrors
-- `positivity_graph.ml` by inspection; they are not a refinement proof of the
-- graph search, and the walks are given as lists of labels rather than
-- read off constructor types.
module Semiring where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Agda.Builtin.Nat using (Nat; zero; suc; _==_; _<_)

  data Occ : Set where
    Mixed Just-neg Just-pos Strict-pos Guard-pos Unused : Occ

  plus : Occ → Occ → Occ
  plus Mixed _ = Mixed
  plus _ Mixed = Mixed
  plus Unused other = other
  plus other Unused = other
  plus Just-neg Just-neg = Just-neg
  plus Just-neg _ = Mixed
  plus _ Just-neg = Mixed
  plus Guard-pos other = other
  plus other Guard-pos = other
  plus Strict-pos other = other
  plus other Strict-pos = other
  plus Just-pos Just-pos = Just-pos

  times : Occ → Occ → Occ
  times Unused _ = Unused
  times _ Unused = Unused
  times Mixed _ = Mixed
  times _ Mixed = Mixed
  times Just-neg Just-neg = Just-pos
  times Just-neg _ = Just-neg
  times _ Just-neg = Just-neg
  times Just-pos _ = Just-pos
  times _ Just-pos = Just-pos
  times Guard-pos _ = Guard-pos
  times _ Guard-pos = Guard-pos
  times Strict-pos Strict-pos = Strict-pos

  not-strictly-positive : Occ → Bool
  not-strictly-positive Mixed = true
  not-strictly-positive Just-neg = true
  not-strictly-positive Just-pos = true
  not-strictly-positive Strict-pos = false
  not-strictly-positive Guard-pos = false
  not-strictly-positive Unused = false

  -- Upstream's derived order compares constructor positions.
  rank : Occ → Nat
  rank Mixed = 0
  rank Just-neg = 1
  rank Just-pos = 2
  rank Strict-pos = 3
  rank Guard-pos = 4
  rank Unused = 5

  -- Deciding a law by evaluating it on every case.
  data T : Bool → Set where
    tt : T true

  _∧_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ _ = false

  _∨ᵇ_ : Bool → Bool → Bool
  true ∨ᵇ _ = true
  false ∨ᵇ b = b

  ∧-left : ∀ a b → T (a ∧ b) → T a
  ∧-left true b _ = tt

  ∧-right : ∀ a b → T (a ∧ b) → T b
  ∧-right true b p = p

  every : (Occ → Bool) → Bool
  every p = p Mixed ∧ (p Just-neg ∧ (p Just-pos ∧ (p Strict-pos ∧
    (p Guard-pos ∧ p Unused))))

  every-sound : ∀ (p : Occ → Bool) → T (every p) → ∀ o → T (p o)
  every-sound p h Mixed = ∧-left _ _ h
  every-sound p h Just-neg = ∧-left _ _ (∧-right (p Mixed) _ h)
  every-sound p h Just-pos =
    ∧-left _ _ (∧-right (p Just-neg) _ (∧-right (p Mixed) _ h))
  every-sound p h Strict-pos =
    ∧-left _ _ (∧-right (p Just-pos) _ (∧-right (p Just-neg) _
      (∧-right (p Mixed) _ h)))
  every-sound p h Guard-pos =
    ∧-left _ _ (∧-right (p Strict-pos) _ (∧-right (p Just-pos) _
      (∧-right (p Just-neg) _ (∧-right (p Mixed) _ h))))
  every-sound p h Unused =
    ∧-right (p Guard-pos) _ (∧-right (p Strict-pos) _
      (∧-right (p Just-pos) _ (∧-right (p Just-neg) _
        (∧-right (p Mixed) _ h))))

  every₂-sound : ∀ (p : Occ → Occ → Bool) → T (every (λ a → every (p a))) → ∀ a b → T (p a b)
  every₂-sound p h a = every-sound (p a) (every-sound (λ a → every (p a)) h a)

  every₃-sound : ∀ (p : Occ → Occ → Occ → Bool) → T (every (λ a → every (λ b → every (p a b)))) →
    ∀ a b c → T (p a b c)
  every₃-sound p h a b =
    every-sound (p a b) (every₂-sound (λ a b → every (p a b)) h a b)

  -- Equality of occurrences through their ranks.
  _≟_ : Occ → Occ → Bool
  a ≟ b = rank a == rank b

  ==-sound : ∀ m n → T (m == n) → m ≡ n
  ==-sound zero zero _ = refl
  ==-sound (suc m) (suc n) p with ==-sound m n p
  ... | refl = refl

  unrank : Nat → Occ
  unrank 0 = Mixed
  unrank 1 = Just-neg
  unrank 2 = Just-pos
  unrank 3 = Strict-pos
  unrank 4 = Guard-pos
  unrank _ = Unused

  unrank-rank : ∀ o → unrank (rank o) ≡ o
  unrank-rank Mixed = refl
  unrank-rank Just-neg = refl
  unrank-rank Just-pos = refl
  unrank-rank Strict-pos = refl
  unrank-rank Guard-pos = refl
  unrank-rank Unused = refl

  ≟-sound : ∀ a b → T (a ≟ b) → a ≡ b
  ≟-sound a b p with unrank-rank a | unrank-rank b | ==-sound (rank a) (rank b) p
  ... | ua | ub | e with rank a | rank b
  ... | _ | _ with e
  ... | refl with ua | ub
  ... | refl | refl = refl

  law₁ : (f g : Occ → Occ) → ∀ a → T (every (λ a → f a ≟ g a)) → f a ≡ g a
  law₁ f g a h = ≟-sound _ _ (every-sound (λ a → f a ≟ g a) h a)

  law₂ : (f g : Occ → Occ → Occ) → ∀ a b →
    T (every (λ a → every (λ b → f a b ≟ g a b))) → f a b ≡ g a b
  law₂ f g a b h = ≟-sound _ _ (every₂-sound (λ a b → f a b ≟ g a b) h a b)

  law₃ : (f g : Occ → Occ → Occ → Occ) → ∀ a b c →
    T (every (λ a → every (λ b → every (λ c → f a b c ≟ g a b c)))) →
    f a b c ≡ g a b c
  law₃ f g a b c h =
    ≟-sound _ _ (every₃-sound (λ a b c → f a b c ≟ g a b c) h a b c)

  -- The semiring laws.
  plus-comm : ∀ a b → plus a b ≡ plus b a
  plus-comm a b = law₂ plus (λ a b → plus b a) a b tt

  plus-assoc : ∀ a b c → plus (plus a b) c ≡ plus a (plus b c)
  plus-assoc a b c =
    law₃ (λ a b c → plus (plus a b) c) (λ a b c → plus a (plus b c)) a b c tt

  plus-identity : ∀ a → plus Unused a ≡ a
  plus-identity a = law₁ (plus Unused) (λ a → a) a tt

  plus-idempotent : ∀ a → plus a a ≡ a
  plus-idempotent a = law₁ (λ a → plus a a) (λ a → a) a tt

  plus-absorbing : ∀ a → plus Mixed a ≡ Mixed
  plus-absorbing a = refl

  times-comm : ∀ a b → times a b ≡ times b a
  times-comm a b = law₂ times (λ a b → times b a) a b tt

  times-assoc : ∀ a b c → times (times a b) c ≡ times a (times b c)
  times-assoc a b c =
    law₃ (λ a b c → times (times a b) c) (λ a b c → times a (times b c))
      a b c tt

  times-identity : ∀ a → times Strict-pos a ≡ a
  times-identity a = law₁ (times Strict-pos) (λ a → a) a tt

  times-zero : ∀ a → times Unused a ≡ Unused
  times-zero a = refl

  distrib : ∀ a b c → times a (plus b c) ≡ plus (times a b) (times a c)
  distrib a b c =
    law₃ (λ a b c → times a (plus b c))
      (λ a b c → plus (times a b) (times a c)) a b c tt

  -- The decision rule is upstream's `o <= JustPos`.
  _⇔ᵇ_ : Bool → Bool → Bool
  true ⇔ᵇ b = b
  false ⇔ᵇ true = false
  false ⇔ᵇ false = true

  ⇔ᵇ-sound : ∀ a b → T (a ⇔ᵇ b) → a ≡ b
  ⇔ᵇ-sound true true _ = refl
  ⇔ᵇ-sound false false _ = refl

  _⇒_ : Bool → Bool → Bool
  true ⇒ b = b
  false ⇒ _ = true

  ⇒-elim : ∀ a b → T (a ⇒ b) → T a → T b
  ⇒-elim true b p _ = p

  rule-is-order : ∀ a → not-strictly-positive a ≡ (rank a < 3)
  rule-is-order a =
    ⇔ᵇ-sound (not-strictly-positive a) (rank a < 3)
      (every-sound (λ a → not-strictly-positive a ⇔ᵇ (rank a < 3)) tt a)

  bad : Occ → Bool
  bad = not-strictly-positive

  -- A sum is bad exactly when one summand is.
  bad-plus : ∀ a b → bad (plus a b) ≡ (bad a ∨ᵇ bad b)
  bad-plus a b =
    ⇔ᵇ-sound (bad (plus a b)) (bad a ∨ᵇ bad b)
      (every₂-sound (λ a b → bad (plus a b) ⇔ᵇ (bad a ∨ᵇ bad b)) tt a b)

  used : Occ → Bool
  used Unused = false
  used _ = true

  -- A product of two used labels is used, and bad exactly when one factor
  -- is.
  used-times : ∀ a b → T (used a) → T (used b) → T (used (times a b))
  used-times a b ua ub =
    ⇒-elim (used a) (used (times a b))
      (⇒-elim (used b) (used a ⇒ used (times a b))
        (every₂-sound (λ a b → used b ⇒ (used a ⇒ used (times a b))) tt a b)
        ub)
      ua

  bad-times : ∀ a b → T (used a) → T (used b) →
    bad (times a b) ≡ (bad a ∨ᵇ bad b)
  bad-times a b ua ub =
    ⇔ᵇ-sound (bad (times a b)) (bad a ∨ᵇ bad b)
      (⇒-elim (used a) (bad (times a b) ⇔ᵇ (bad a ∨ᵇ bad b))
        (⇒-elim (used b) (used a ⇒ (bad (times a b) ⇔ᵇ (bad a ∨ᵇ bad b)))
          (every₂-sound
            (λ a b → used b ⇒ (used a ⇒
              (bad (times a b) ⇔ᵇ (bad a ∨ᵇ bad b))))
            tt a b)
          ub)
        ua)

  -- Walks. A walk's label is the product of its edges; the label of a set
  -- of walks is the sum of theirs.
  product : List Occ → Occ
  product [] = Strict-pos
  product (e ∷ es) = times e (product es)

  sum : List Occ → Occ
  sum [] = Unused
  sum (w ∷ ws) = plus w (sum ws)

  any : (Occ → Bool) → List Occ → Bool
  any p [] = false
  any p (x ∷ xs) = p x ∨ᵇ any p xs

  all : (Occ → Bool) → List Occ → Bool
  all p [] = true
  all p (x ∷ xs) = p x ∧ all p xs

  -- The rule rejects the sum exactly when some walk is bad.
  bad-sum : ∀ ws → bad (sum ws) ≡ any bad ws
  bad-sum [] = refl
  bad-sum (w ∷ ws) with bad-plus w (sum ws)
  ... | e rewrite bad-sum ws = e

  -- A walk whose edges are all used is used, and bad exactly when one of
  -- its edges is.
  used-product : ∀ es → T (all used es) → T (used (product es))
  used-product [] _ = tt
  used-product (e ∷ es) h =
    used-times e (product es) (∧-left (used e) _ h)
      (used-product es (∧-right (used e) _ h))

  bad-product : ∀ es → T (all used es) → bad (product es) ≡ any bad es
  bad-product [] _ = refl
  bad-product (e ∷ es) h
    with bad-times e (product es) (∧-left (used e) _ h)
           (used-product es (∧-right (used e) _ h))
  ... | eq rewrite bad-product es (∧-right (used e) _ h) = eq

  -- Decision 0727. For an inductive record with no explicit eta
  -- directive, every recursive walk must go through a guard.
  module AutomaticEta where
    automatic : Occ → Bool
    automatic Unused = true
    automatic Guard-pos = true
    automatic _ = false

    -- Alternative walks are combined by conjunction. In particular
    -- the empty collection of recursive walks permits automatic eta.
    automatic-plus : ∀ a b → automatic (plus a b) ≡ (automatic a ∧ automatic b)
    automatic-plus a b = ⇔ᵇ-sound _ _
      (every₂-sound (λ a b → automatic (plus a b) ⇔ᵇ (automatic a ∧ automatic b)) tt a b)

    automatic-sum : ∀ ws → automatic (sum ws) ≡ all automatic ws
    automatic-sum [] = refl
    automatic-sum (w ∷ ws) with automatic-plus w (sum ws)
    ... | eq rewrite automatic-sum ws = eq

    -- Within a single walk either part can supply the guard, but it
    -- cannot rescue a violation of strict positivity.
    automatic-times : ∀ a b → automatic (times a b) ≡
      ((bad (times a b) ⇒ false) ∧ (automatic a ∨ᵇ automatic b))
    automatic-times a b = ⇔ᵇ-sound _ _
      (every₂-sound (λ a b → automatic (times a b) ⇔ᵇ
        ((bad (times a b) ⇒ false) ∧ (automatic a ∨ᵇ automatic b))) tt a b)

    combine : ∀ x y p q →
      (((x ∨ᵇ y) ⇒ false) ∧ (p ∨ᵇ ((y ⇒ false) ∧ q))) ≡
      (((x ∨ᵇ y) ⇒ false) ∧ (p ∨ᵇ q))
    combine true y p q = refl
    combine false true p q = refl
    combine false false p q = refl

    guard : Occ → Bool
    guard Guard-pos = true
    guard _ = false

    used-guard : ∀ a → T (used a) → automatic a ≡ guard a
    used-guard Mixed _ = refl
    used-guard Just-neg _ = refl
    used-guard Just-pos _ = refl
    used-guard Strict-pos _ = refl
    used-guard Guard-pos _ = refl

    -- The graph omits Unused edges. Every other walk needs a guard.
    automatic-product : ∀ es → T (all used es) →
      automatic (product es) ≡ ((any bad es ⇒ false) ∧ any guard es)
    automatic-product [] _ = refl
    automatic-product (e ∷ es) h
      rewrite automatic-times e (product es)
            | bad-product (e ∷ es) h
            | automatic-product es (∧-right (used e) _ h)
            | used-guard e (∧-left (used e) _ h)
      = combine (bad e) (any bad es) (guard e) (any guard es)

    labels : List (List Occ) → List Occ
    labels [] = []
    labels (es ∷ ws) = product es ∷ labels ws

    present : List (List Occ) → Bool
    present [] = true
    present (es ∷ ws) = all used es ∧ present ws

    all-guarded : List (List Occ) → Bool
    all-guarded [] = true
    all-guarded (es ∷ ws) = ((any bad es ⇒ false) ∧ any guard es) ∧ all-guarded ws

    automatic-record : ∀ ws → T (present ws) →
      automatic (sum (labels ws)) ≡ all-guarded ws
    automatic-record [] _ = refl
    automatic-record (es ∷ ws) h
      rewrite automatic-plus (product es) (sum (labels ws))
            | automatic-product es (∧-left (all used es) _ h)
            | automatic-record ws (∧-right (all used es) _ h)
      = refl

    -- An intervening datatype guards the mutual cycle. An alternative
    -- route consisting only of record edges disables automatic eta.
    guarded : automatic (product (Strict-pos ∷ Guard-pos ∷ [])) ≡ true
    guarded = refl

    unguarded-route : automatic (sum
      (product (Strict-pos ∷ Guard-pos ∷ []) ∷
       product (Strict-pos ∷ Strict-pos ∷ []) ∷ [])) ≡ false
    unguarded-route = refl

  -- The three occurrences of the model above are a quotient: `Unused` is
  -- ∅, `StrictPos` and `GuardPos` are ⊕, and the bad occurrences are ⊖.
  collapse : Occ → Occurrence
  collapse Unused = ∅
  collapse Strict-pos = ⊕
  collapse Guard-pos = ⊕
  collapse Mixed = ⊖
  collapse Just-neg = ⊖
  collapse Just-pos = ⊖

  code : Occurrence → Nat
  code ∅ = 0
  code ⊕ = 1
  code ⊖ = 2

  same : Occurrence → Occurrence → Bool
  same a b = code a == code b

  same-sound : ∀ a b → T (same a b) → a ≡ b
  same-sound ∅ ∅ _ = refl
  same-sound ⊕ ⊕ _ = refl
  same-sound ⊖ ⊖ _ = refl

  collapse-plus : ∀ a b → collapse (plus a b) ≡ collapse a ∨ collapse b
  collapse-plus a b =
    same-sound (collapse (plus a b)) (collapse a ∨ collapse b)
      (every₂-sound (λ a b → same (collapse (plus a b))
        (collapse a ∨ collapse b)) tt a b)

  collapse-times : ∀ a b → T (used a) →
    collapse (times a b) ≡ collapse a ∙ collapse b
  collapse-times a b ua =
    same-sound (collapse (times a b)) (collapse a ∙ collapse b)
      (⇒-elim (used a) (same (collapse (times a b)) (collapse a ∙ collapse b))
        (every₂-sound (λ a b → used a ⇒ same (collapse (times a b))
          (collapse a ∙ collapse b)) tt a b)
        ua)

  -- A bad occurrence collapses to ⊖ and a good used one to ⊕.
  collapse-bad : ∀ a → T (bad a) → collapse a ≡ ⊖
  collapse-bad a h =
    same-sound (collapse a) ⊖
      (⇒-elim (bad a) (same (collapse a) ⊖)
        (every-sound (λ a → bad a ⇒ same (collapse a) ⊖) tt a) h)
