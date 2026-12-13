{-# OPTIONS --safe --without-K #-}

module positivity where

open import Agda.Builtin.Equality using (_≡_; refl)

-- A transparent application combinator exposes the strictly positive Box
-- parameter even when the recursive field is defined through an alias.
module InlineApplication where
  apply : {A B : Set₁} → (A → B) → A → B
  apply f x = f x
  {-# INLINE apply #-}

  data Box (A : Set) : Set where
    box : A → Box A

  data Tree : Set
  Children : Set
  data Tree where
    node : Children → Tree
  Children = apply Box (apply Box Tree)

  exposes : Children ≡ Box (Box Tree)
  exposes = refl

-- How a datatype occurs in the type of a constructor field: not at all (∅),
-- only strictly positively (⊕), or in some other way (⊖). A definition is
-- accepted when every field is ∅ or ⊕.
data Occurrence : Set where
  ∅ ⊕ ⊖ : Occurrence

-- Occurrences in two parts of a type combine to the worse one.
infixl 6 _∨_

_∨_ : Occurrence → Occurrence → Occurrence
∅ ∨ o = o
⊕ ∨ ∅ = ⊕
⊕ ∨ ⊕ = ⊕
⊕ ∨ ⊖ = ⊖
⊖ ∨ o = ⊖

-- Under an argument position: a strictly positive position keeps the
-- occurrence, any other position turns it into ⊖.
infixl 7 _∙_

_∙_ : (position inner : Occurrence) → Occurrence
p ∙ ∅ = ∅
∅ ∙ ⊕ = ⊖
∅ ∙ ⊖ = ⊖
⊕ ∙ ⊕ = ⊕
⊕ ∙ ⊖ = ⊖
⊖ ∙ ⊕ = ⊖
⊖ ∙ ⊖ = ⊖

∨-identityˡ : ∀ o → ∅ ∨ o ≡ o
∨-identityˡ o = refl

∨-identityʳ : ∀ o → o ∨ ∅ ≡ o
∨-identityʳ ∅ = refl
∨-identityʳ ⊕ = refl
∨-identityʳ ⊖ = refl

∨-idem : ∀ o → o ∨ o ≡ o
∨-idem ∅ = refl
∨-idem ⊕ = refl
∨-idem ⊖ = refl

∨-comm : ∀ a b → a ∨ b ≡ b ∨ a
∨-comm ∅ ∅ = refl
∨-comm ∅ ⊕ = refl
∨-comm ∅ ⊖ = refl
∨-comm ⊕ ∅ = refl
∨-comm ⊕ ⊕ = refl
∨-comm ⊕ ⊖ = refl
∨-comm ⊖ ∅ = refl
∨-comm ⊖ ⊕ = refl
∨-comm ⊖ ⊖ = refl

∨-assoc : ∀ a b c → (a ∨ b) ∨ c ≡ a ∨ (b ∨ c)
∨-assoc ∅ b c = refl
∨-assoc ⊕ ∅ c = refl
∨-assoc ⊕ ⊕ ∅ = refl
∨-assoc ⊕ ⊕ ⊕ = refl
∨-assoc ⊕ ⊕ ⊖ = refl
∨-assoc ⊕ ⊖ c = refl
∨-assoc ⊖ b c = refl

-- One bad occurrence anywhere rejects the whole field.
⊖-absorbs : ∀ o → o ∨ ⊖ ≡ ⊖
⊖-absorbs ∅ = refl
⊖-absorbs ⊕ = refl
⊖-absorbs ⊖ = refl

-- An absent datatype stays absent under any position.
∙-absent : ∀ p → p ∙ ∅ ≡ ∅
∙-absent p = refl

-- Nesting inside a strictly positive parameter, such as List D, is harmless.
∙-positive : ∀ o → ⊕ ∙ o ≡ o
∙-positive ∅ = refl
∙-positive ⊕ = refl
∙-positive ⊖ = refl

-- Under any other position an occurrence is bad: (D → A) → D is rejected.
∙-negative : ∀ p → ⊖ ∙ ⊕ ≡ ⊖ ∨ p ∙ ∅
∙-negative p = refl

-- To the left of an arrow every occurrence is bad.
left-of-arrow : Occurrence → Occurrence
left-of-arrow o = ⊖ ∙ o

left-of-arrow-bad : ∀ o → left-of-arrow o ∨ o ≡ left-of-arrow o ∨ ⊖ ∙ o
left-of-arrow-bad ∅ = refl
left-of-arrow-bad ⊕ = refl
left-of-arrow-bad ⊖ = refl

-- A position that is not strictly positive never yields ⊕.
data ⊥ : Set where

never-positive : ∀ o → ⊖ ∙ o ≡ ⊕ → ⊥
never-positive ∅ ()
never-positive ⊕ ()
never-positive ⊖ ()

-- That strict positivity makes datatypes well-founded is the standard
-- metatheory of inductive types and is assumed, not proved here.

------------------------------------------------------------------------
-- Mutual definitions: a bad occurrence on a cycle

-- In a mutual block, a definition can occur in itself through the others.
-- `check` in `positivity.ml` looks, for each definition in turn, only at
-- occurrences of that definition and of definitions not yet marked as
-- defined. Once D is defined, an occurrence of D in E is invisible while E
-- is checked, so `D = d : E → D`, `E = e : (D → ⊥) → E` is accepted at this
-- commit, though E occurs in itself to the left of an arrow through D.
--
-- The model is an occurrence graph: an edge a → b labelled o says that b
-- occurs in a field of a with occurrence o (⊕ or ⊖, never ∅). A walk from
-- a to c composes its labels with `_∙_`, so its label is how c occurs in a
-- through the walk. It proves that a definition occurs in itself badly
-- (a closed walk labelled ⊖) exactly when some ⊖ edge lies on a cycle,
-- so a checker may decide positivity per strongly connected component:
-- reject exactly the ⊖ edges whose target reaches their source. It also
-- shows that a block with no ⊖ edge among its members has no bad cycle, and
-- that the order-dependent check above misses the example. The model omits
-- parameters (`info.positive`), indices, records, and how edges are read
-- off constructor types; it is not a proof about `positivity.ml`.

data _⊎_ (A B : Set) : Set where
  left : A → A ⊎ B
  right : B → A ⊎ B

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

infixr 4 _,_
infixr 2 _×_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

data Present : Occurrence → Set where
  ⊕ : Present ⊕
  ⊖ : Present ⊖

module Mutual
  (Node : Set)
  (Edge : Node → Node → Occurrence → Set)
  (present : ∀ {a b o} → Edge a b o → Present o) where

  data Walk : Node → Node → Occurrence → Set where
    edge : ∀ {a b o} → Edge a b o → Walk a b o
    step : ∀ {a b c p q} → Edge a b p → Walk b c q → Walk a c (p ∙ q)

  -- Reachability, ignoring labels, including the empty walk.
  data Reach : Node → Node → Set where
    here : ∀ {a} → Reach a a
    there : ∀ {a b c o} → Edge a b o → Reach b c → Reach a c

  reach-++ : ∀ {a b c} → Reach a b → Reach b c → Reach a c
  reach-++ here r = r
  reach-++ (there e r) s = there e (reach-++ r s)

  walk-reach : ∀ {a c o} → Walk a c o → Reach a c
  walk-reach (edge e) = there e here
  walk-reach (step e w) = there e (walk-reach w)

  walk-present : ∀ {a c o} → Walk a c o → Present o
  walk-present (edge e) = present e
  walk-present (step e w) with present e | walk-present w
  ... | ⊕ | ⊕ = ⊕
  ... | ⊕ | ⊖ = ⊖
  ... | ⊖ | ⊕ = ⊖
  ... | ⊖ | ⊖ = ⊖

  record BadEdge (a c : Node) : Set where
    constructor bad
    field
      {from to} : Node
      before : Reach a from
      negative : Edge from to ⊖
      after : Reach to c

  -- A walk labelled ⊖ passes through a ⊖ edge.
  walk-bad : ∀ {a c o} → Walk a c o → o ≡ ⊖ → BadEdge a c
  walk-bad (edge e) refl = bad here e here
  walk-bad (step e w) label with present e | walk-present w
  ... | ⊖ | _ = bad here e (walk-reach w)
  ... | ⊕ | ⊖ with walk-bad w refl
  ...   | bad before negative after = bad (there e before) negative after
  walk-bad (step e w) () | ⊕ | ⊕

  -- A ⊖ edge followed by a way back is a closed walk labelled ⊖.
  reach-walk : ∀ {a c} → Reach a c → (a ≡ c) ⊎ Σ Occurrence (λ o → Walk a c o)
  reach-walk here = left refl
  reach-walk (there {o = o} e r) with reach-walk r
  ... | left refl = right (o , edge e)
  ... | right (q , w) = right (_ , step e w)

  ⊖-∙ : ∀ {o} → Present o → ⊖ ∙ o ≡ ⊖
  ⊖-∙ ⊕ = refl
  ⊖-∙ ⊖ = refl

  relabel : ∀ {a c o o′} → Walk a c o → o ≡ o′ → Walk a c o′
  relabel w refl = w

  cycle-walk : ∀ {x y} → Edge x y ⊖ → Reach y x → Walk x x ⊖
  cycle-walk e r with reach-walk r
  ... | left refl = edge e
  ... | right (q , w) = relabel (step e w) (⊖-∙ (walk-present w))

  -- A definition occurs badly in itself exactly when a ⊖ edge lies on a
  -- cycle.
  bad-cycle : ∀ {a} → Walk a a ⊖ → Σ Node (λ x → Σ Node (λ y → Edge x y ⊖ × Reach y x))
  bad-cycle w with walk-bad w refl
  ... | bad {from} {to} before negative after = from , to , negative , reach-++ after before

  cycle-bad : ∀ {x y} → Edge x y ⊖ → Reach y x → Σ Node (λ a → Walk a a ⊖)
  cycle-bad {x} e r = x , cycle-walk e r

  -- A block with no ⊖ edge has no bad cycle.
  all-positive : (∀ {a b} → Edge a b ⊖ → ⊥) → ∀ {a} → Walk a a ⊖ → ⊥
  all-positive none w with bad-cycle w
  ... | _ , _ , negative , _ = none negative

-- The order-dependent check misses the bad cycle of the example.
module Example where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)

  data Name : Set where
    D E : Name

  -- `d : E → D` and `e : (D → ⊥) → E`.
  data Edge : Name → Name → Occurrence → Set where
    d-field : Edge D E ⊕
    e-field : Edge E D ⊖

  present : ∀ {a b o} → Edge a b o → Present o
  present d-field = ⊕
  present e-field = ⊖

  open Mutual Name Edge present using (Walk; step; edge)

  e-in-e : Walk E E ⊖
  e-in-e = step e-field (edge d-field)

  -- The checker's view: the occurrences in a definition's fields.
  fields : Name → List (Σ Name (λ _ → Occurrence))
  fields D = (E , ⊕) ∷ []
  fields E = (D , ⊖) ∷ []

  same : Name → Name → Bool
  same D D = true
  same E E = true
  same _ _ = false

  member : Name → List Name → Bool
  member a [] = false
  member a (b ∷ bs) with same a b
  ... | true = true
  ... | false = member a bs

  -- An occurrence is examined when it names the definition being checked
  -- or one not yet defined; `⊖` among the examined ones rejects.
  examined-bad : Name → List Name → List (Σ Name (λ _ → Occurrence)) → Bool
  examined-bad self defined [] = false
  examined-bad self defined ((b , ⊖) ∷ rest) with same b self | member b defined
  ... | true | _ = true
  ... | false | false = true
  ... | false | true = examined-bad self defined rest
  examined-bad self defined ((b , _) ∷ rest) = examined-bad self defined rest

  -- Check the definitions in order, marking each defined after its check.
  in-order : List Name → List Name → Bool
  in-order defined [] = true
  in-order defined (a ∷ rest) with examined-bad a defined (fields a)
  ... | true = false
  ... | false = in-order (a ∷ defined) rest

  -- Checking D first accepts the block, although E occurs badly in E.
  missed : in-order [] (D ∷ E ∷ []) ≡ true
  missed = refl

  -- Checking E first rejects it: the verdict depends on the order.
  caught : in-order [] (E ∷ D ∷ []) ≡ false
  caught = refl

------------------------------------------------------------------------
-- Deciding the cycle rule by bounded reachability

-- `Mutual` characterizes a bad block: some ⊖ edge whose target reaches its
-- source. This section gives a procedure that decides it on a finite block
-- and proves the procedure correct against that characterization.
--
-- A block is a list of arcs (a , b , o) over nodes with decidable equality,
-- every node listed in `nodes`. Arcs labelled ∅ are not edges. `reach? k`
-- asks whether b can be reached from a in at most k edges, and `rejects`
-- asks, for each ⊖ arc a → b, whether `reach? (length nodes) b a` holds.
-- `rejects-sound` and `rejects-complete` prove that `rejects` is true exactly
-- when some definition occurs in itself through a walk labelled ⊖. The
-- bound `length nodes` suffices because a walk with a repeated node can be
-- shortened (`shorten`) and a walk without one has at most `length nodes`
-- edges (`unique-bound`).
--
-- This is a specification of a decision procedure on the model, not of
-- `positivity.ml`. The order-dependent check shown incomplete above has
-- since been replaced by a strongly connected component computation.
-- `Graph.Components` proves that any labelling meeting the specification
-- of components agrees with the bounded search here.
module Decide where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Agda.Builtin.Nat using (Nat; zero; suc)

  ⊥-elim : {A : Set} → ⊥ → A
  ⊥-elim ()

  cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
  cong-suc refl = refl

  data Dec (A : Set) : Set where
    yes : A → Dec A
    no : (A → ⊥) → Dec A

  does : {A : Set} → Dec A → Bool
  does (yes _) = true
  does (no _) = false

  does-sound : {A : Set} (d : Dec A) → does d ≡ true → A
  does-sound (yes a) _ = a
  does-sound (no _) ()

  does-yes : {A : Set} (d : Dec A) → A → does d ≡ true
  does-yes (yes _) _ = refl
  does-yes (no n) a = ⊥-elim (n a)

  infix 4 _∈_ _≤_

  data _∈_ {A : Set} (x : A) : List A → Set where
    here : ∀ {xs} → x ∈ (x ∷ xs)
    there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

  data _≤_ : Nat → Nat → Set where
    z≤n : ∀ {n} → zero ≤ n
    s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

  ≤-cast : ∀ {m n n′} → m ≤ n → n ≡ n′ → m ≤ n′
  ≤-cast le refl = le

  length : {A : Set} → List A → Nat
  length [] = zero
  length (_ ∷ xs) = suc (length xs)

  infixr 6 _&&_
  infixr 5 _||_

  _&&_ : Bool → Bool → Bool
  true && b = b
  false && _ = false

  _||_ : Bool → Bool → Bool
  true || _ = true
  false || b = b

  &&-left : ∀ {a b} → a && b ≡ true → a ≡ true
  &&-left {true} _ = refl
  &&-left {false} ()

  &&-right : ∀ {a b} → a && b ≡ true → b ≡ true
  &&-right {true} p = p
  &&-right {false} ()

  &&-intro : ∀ {a b} → a ≡ true → b ≡ true → a && b ≡ true
  &&-intro refl refl = refl

  ||-cases : ∀ {a b} → a || b ≡ true → (a ≡ true) ⊎ (b ≡ true)
  ||-cases {true} _ = left refl
  ||-cases {false} p = right p

  ||-left : ∀ {a} b → a ≡ true → a || b ≡ true
  ||-left _ refl = refl

  ||-right : ∀ a {b} → b ≡ true → a || b ≡ true
  ||-right true _ = refl
  ||-right false p = p

  any : {A : Set} → (A → Bool) → List A → Bool
  any f [] = false
  any f (x ∷ xs) = f x || any f xs

  any-true : {A : Set} (f : A → Bool) (xs : List A) → any f xs ≡ true →
    Σ A (λ x → x ∈ xs × f x ≡ true)
  any-true f [] ()
  any-true f (x ∷ xs) p with ||-cases {f x} p
  ... | left q = x , here , q
  ... | right q with any-true f xs q
  ...   | y , m , r = y , there m , r

  any-intro : {A : Set} (f : A → Bool) {x : A} {xs : List A} → x ∈ xs →
    f x ≡ true → any f xs ≡ true
  any-intro f here p = ||-left _ p
  any-intro f (there {y} m) p = ||-right (f y) (any-intro f m p)

  live : Occurrence → Bool
  live ∅ = false
  live ⊕ = true
  live ⊖ = true

  live-present : ∀ o → live o ≡ true → Present o
  live-present ∅ ()
  live-present ⊕ _ = ⊕
  live-present ⊖ _ = ⊖

  present-live : ∀ {o} → Present o → live o ≡ true
  present-live ⊕ = refl
  present-live ⊖ = refl

  negative : Occurrence → Bool
  negative ∅ = false
  negative ⊕ = false
  negative ⊖ = true

  negative-⊖ : ∀ o → negative o ≡ true → o ≡ ⊖
  negative-⊖ ∅ ()
  negative-⊖ ⊕ ()
  negative-⊖ ⊖ _ = refl

  module Graph
    (Node : Set)
    (_≟_ : (a b : Node) → Dec (a ≡ b))
    (nodes : List Node)
    (listed : ∀ a → a ∈ nodes)
    (arcs : List (Node × Node × Occurrence)) where

    -- An edge is a listed arc whose label is present.
    Edge : Node → Node → Occurrence → Set
    Edge a b o = Present o × ((a , b , o) ∈ arcs)

    edge-present : ∀ {a b o} → Edge a b o → Present o
    edge-present (p , _) = p

    open Mutual Node Edge edge-present
      using (Walk; Reach; here; there; reach-++; cycle-bad; bad-cycle)

    _==_ : Node → Node → Bool
    a == b = does (a ≟ b)

    ==-sound : ∀ a b → a == b ≡ true → a ≡ b
    ==-sound a b p = does-sound (a ≟ b) p

    ==-refl : ∀ a → a == a ≡ true
    ==-refl a = does-yes (a ≟ a) refl

    -- Following one arc out of a, then asking `next` about its target.
    follows : (Node → Bool) → Node → Node × Node × Occurrence → Bool
    follows next a (x , y , o) = (x == a) && live o && next y

    reach? : Nat → Node → Node → Bool
    reach? zero a b = a == b
    reach? (suc k) a b = (a == b) || any (follows (λ y → reach? k y b) a) arcs

    reach-≡ : ∀ {a b} → a ≡ b → Reach a b
    reach-≡ refl = here

    edge-≡ : ∀ {x a y o} → x ≡ a → Present o → (x , y , o) ∈ arcs → Edge a y o
    edge-≡ refl p m = p , m

    reach?-sound : ∀ k a b → reach? k a b ≡ true → Reach a b
    reach?-sound zero a b p = reach-≡ (==-sound a b p)
    reach?-sound (suc k) a b p with ||-cases {a == b} p
    ... | left q = reach-≡ (==-sound a b q)
    ... | right q with any-true (follows (λ y → reach? k y b) a) arcs q
    ...   | (x , y , o) , m , ok =
      there
        (edge-≡ (==-sound x a (&&-left ok))
          (live-present o (&&-left (&&-right {x == a} ok))) m)
        (reach?-sound k y b (&&-right {live o} (&&-right {x == a} ok)))

    -- Walks of at most k edges.
    data ReachIn : Nat → Node → Node → Set where
      stop : ∀ {k a} → ReachIn k a a
      go : ∀ {k a b c o} → Edge a b o → ReachIn k b c → ReachIn (suc k) a c

    reach?-complete : ∀ {k a b} → ReachIn k a b → reach? k a b ≡ true
    reach?-complete {zero} {a} stop = ==-refl a
    reach?-complete {suc k} {a} stop = ||-left _ (==-refl a)
    reach?-complete {suc k} {a} {c} (go (p , m) r) =
      ||-right (a == c)
        (any-intro (follows (λ y → reach? k y c) a) m
          (&&-intro (==-refl a) (&&-intro (present-live p) (reach?-complete r))))

    widen : ∀ {k m a b} → ReachIn k a b → k ≤ m → ReachIn m a b
    widen stop _ = stop
    widen (go e r) (s≤s le) = go e (widen r le)

    -- The nodes a walk leaves, in order.
    visits : ∀ {a b} → Reach a b → List Node
    visits here = []
    visits (there {a} _ r) = a ∷ visits r

    reach-in : ∀ {a b} (r : Reach a b) → ReachIn (length (visits r)) a b
    reach-in here = stop
    reach-in (there e r) = go e (reach-in r)

    data Unique : List Node → Set where
      none : Unique []
      fresh : ∀ {x xs} → (x ∈ xs → ⊥) → Unique xs → Unique (x ∷ xs)

    record Simple (a b : Node) : Set where
      constructor simple
      field
        walk : Reach a b
        unique : Unique (visits walk)

    -- The rest of a simple walk from a node it leaves is simple.
    from : ∀ {x a b} (r : Reach a b) → Unique (visits r) → x ∈ visits r → Simple x b
    from here none ()
    from (there e r) u here = simple (there e r) u
    from (there e r) (fresh _ u) (there m) = from r u m

    in-head : ∀ {x y : Node} {ys} → x ≡ y → x ∈ (y ∷ ys)
    in-head refl = here

    not-in-[] : ∀ {x : Node} → x ∈ [] → ⊥
    not-in-[] ()

    not-in : ∀ {x y : Node} {ys} → (x ≡ y → ⊥) → (x ∈ ys → ⊥) → x ∈ (y ∷ ys) → ⊥
    not-in x≠y _ here = x≠y refl
    not-in _ x∉ys (there m) = x∉ys m

    _∈?_ : (x : Node) (ys : List Node) → Dec (x ∈ ys)
    x ∈? [] = no not-in-[]
    x ∈? (y ∷ ys) with x ≟ y
    ... | yes x≡y = yes (in-head x≡y)
    ... | no x≠y with x ∈? ys
    ...   | yes m = yes (there m)
    ...   | no x∉ys = no (not-in x≠y x∉ys)

    -- Cut every loop out of a walk.
    shorten : ∀ {a b} → Reach a b → Simple a b
    shorten here = simple here none
    shorten (there {a} e r) with shorten r
    ... | simple s u with a ∈? visits s
    ...   | yes m = from s u m
    ...   | no a∉s = simple (there e s) (fresh a∉s u)

    remove : ∀ {x : Node} {ys} → x ∈ ys → List Node
    remove (here {xs}) = xs
    remove (there {y} m) = y ∷ remove m

    remove-length : ∀ {x : Node} {ys} (m : x ∈ ys) → length ys ≡ suc (length (remove m))
    remove-length here = refl
    remove-length (there m) = cong-suc (remove-length m)

    keep : ∀ {x y : Node} {ys} (m : x ∈ ys) → y ∈ ys → (y ≡ x → ⊥) → y ∈ remove m
    keep here here y≠x = ⊥-elim (y≠x refl)
    keep here (there n) _ = n
    keep (there m) here _ = here
    keep (there m) (there n) y≠x = there (keep m n y≠x)

    ≡-in : ∀ {z x : Node} {xs} → z ≡ x → z ∈ xs → x ∈ xs
    ≡-in refl n = n

    -- A list without repeats, drawn from ys, is no longer than ys.
    unique-bound : ∀ {xs ys : List Node} → Unique xs → (∀ z → z ∈ xs → z ∈ ys) →
      length xs ≤ length ys
    unique-bound none _ = z≤n
    unique-bound {x ∷ xs} {ys} (fresh x∉xs u) sub =
      ≤-cast
        (s≤s (unique-bound u (λ z n →
          keep (sub x here) (sub z (there n)) (λ z≡x → x∉xs (≡-in z≡x n)))))
        (remove-length (sub x here) ⁻¹)
      where
        _⁻¹ : ∀ {m n : Nat} → m ≡ n → n ≡ m
        refl ⁻¹ = refl

    -- Every reachable node is reached within `length nodes` edges.
    complete : ∀ {a b} → Reach a b → reach? (length nodes) a b ≡ true
    complete r with shorten r
    ... | simple s u =
      reach?-complete (widen (reach-in s) (unique-bound u (λ z _ → listed z)))

    -- The cycle rule: reject when the target of some ⊖ arc reaches its
    -- source.
    cyclic : Node × Node × Occurrence → Bool
    cyclic (x , y , o) = negative o && reach? (length nodes) y x

    rejects : Bool
    rejects = any cyclic arcs

    negative-edge : ∀ {x y o} → o ≡ ⊖ → (x , y , o) ∈ arcs → Edge x y ⊖
    negative-edge refl m = ⊖ , m

    rejects-sound : rejects ≡ true → Σ Node (λ a → Walk a a ⊖)
    rejects-sound p with any-true cyclic arcs p
    ... | (x , y , o) , m , ok =
      cycle-bad (negative-edge (negative-⊖ o (&&-left ok)) m)
        (reach?-sound (length nodes) y x (&&-right {negative o} ok))

    rejects-complete : ∀ {a} → Walk a a ⊖ → rejects ≡ true
    rejects-complete w with bad-cycle w
    ... | x , y , (_ , m) , r = any-intro cyclic m (complete r)

    clash : ∀ {b} → b ≡ true → b ≡ false → ⊥
    clash refl ()

    -- An accepted block has no definition that occurs badly in itself.
    accepts-sound : rejects ≡ false → ∀ {a} → Walk a a ⊖ → ⊥
    accepts-sound p w = clash (rejects-complete w) p

    ----------------------------------------------------------------------
    -- Strongly connected components decide the same property

    -- `positivity.ml` labels every node with its strongly connected
    -- component (Tarjan's algorithm) and rejects a ⊖ arc whose two ends
    -- have the same label. `Components` takes any labelling that meets the
    -- specification of components, two nodes share a label exactly when
    -- each reaches the other, and proves that the check agrees with
    -- `rejects` arc by arc. `Representative` gives one such labelling: a
    -- node's label is the first listed node that it reaches and that
    -- reaches it. That Tarjan's algorithm meets the specification is the
    -- standard result and is not proved here.

    bool-ext : ∀ a b → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
    bool-ext true true _ _ = refl
    bool-ext false false _ _ = refl
    bool-ext true false f _ = flip (f refl)
      where
        flip : false ≡ true → true ≡ false
        flip ()
    bool-ext false true _ g = g refl

    ≡-== : ∀ {a b} → a ≡ b → a == b ≡ true
    ≡-== {a} refl = ==-refl a

    any-cong : {A : Set} (f g : A → Bool) (xs : List A) → (∀ {x} → x ∈ xs → f x ≡ g x) →
      any f xs ≡ any g xs
    any-cong f g [] _ = refl
    any-cong f g (x ∷ xs) eq with f x | g x | eq here
    ... | true | .true | refl = refl
    ... | false | .false | refl = any-cong f g xs (λ m → eq (there m))

    module Components
      (component : Node → Node)
      (same : ∀ {a b} → component a ≡ component b → Reach a b × Reach b a)
      (merged : ∀ {a b} → Reach a b → Reach b a → component a ≡ component b)
      where
      -- The check of `positivity.ml`: a ⊖ arc inside one component.
      inside : Node × Node × Occurrence → Bool
      inside (x , y , o) = negative o && (component x == component y)

      rejects-components : Bool
      rejects-components = any inside arcs

      agree : ∀ {arc} → arc ∈ arcs → inside arc ≡ cyclic arc
      agree {x , y , ∅} m = refl
      agree {x , y , ⊕} m = refl
      agree {x , y , ⊖} m = bool-ext (component x == component y) (reach? (length nodes) y x) forth back
        where
          forth : component x == component y ≡ true → reach? (length nodes) y x ≡ true
          forth p = complete (Σ.snd (same (==-sound _ _ p)))

          back : reach? (length nodes) y x ≡ true → component x == component y ≡ true
          back p = ≡-== (merged (there (⊖ , m) here) (reach?-sound (length nodes) y x p))

      components-agree : rejects-components ≡ rejects
      components-agree = any-cong inside cyclic arcs agree

    module Representative where
      mutual? : Node → Node → Bool
      mutual? a n = reach? (length nodes) a n && reach? (length nodes) n a

      mutual?-sound : ∀ {a n} → mutual? a n ≡ true → Reach a n × Reach n a
      mutual?-sound {a} {n} p =
        reach?-sound (length nodes) a n (&&-left p) ,
        reach?-sound (length nodes) n a (&&-right {reach? (length nodes) a n} p)

      mutual?-complete : ∀ {a n} → Reach a n → Reach n a → mutual? a n ≡ true
      mutual?-complete r s = &&-intro (complete r) (complete s)

      pick : Bool → Node → Node → Node
      pick true x _ = x
      pick false _ r = r

      first : (Node → Bool) → List Node → Node → Node
      first p [] d = d
      first p (x ∷ xs) d = pick (p x) x (first p xs d)

      Found : (Node → Bool) → List Node → Set
      Found p xs = Σ Node (λ x → x ∈ xs × p x ≡ true)

      found-tail : ∀ {p x xs} → p x ≡ false → Found p (x ∷ xs) → Found p xs
      found-tail q (y , here , r) = ⊥-elim (clash r q)
      found-tail q (y , there m , r) = y , m , r

      first-found : ∀ p xs d → Found p xs → p (first p xs d) ≡ true
      first-found p (x ∷ xs) d f with p x in q
      ... | true = q
      ... | false = first-found p xs d (found-tail q f)

      first-ext : ∀ p q xs d e → (∀ n → p n ≡ q n) → Found p xs → first p xs d ≡ first q xs e
      first-ext p q (x ∷ xs) d e pq f with p x in px | q x in qx
      ... | true | true = refl
      ... | false | false = first-ext p q xs d e pq (found-tail px f)
      ... | true | false = ⊥-elim (clash (trans′ (pq x ⁻¹″) px) qx)
        where
          _⁻¹″ : ∀ {m n : Bool} → m ≡ n → n ≡ m
          refl ⁻¹″ = refl
          trans′ : ∀ {l m n : Bool} → l ≡ m → m ≡ n → l ≡ n
          trans′ refl r = r
      ... | false | true = ⊥-elim (clash (trans′ (pq x) qx) px)
        where
          trans′ : ∀ {l m n : Bool} → l ≡ m → m ≡ n → l ≡ n
          trans′ refl r = r

      representative : Node → Node
      representative a = first (mutual? a) nodes a

      own : ∀ a → Found (mutual? a) nodes
      own a = a , listed a , mutual?-complete here here

      in-own : ∀ a → mutual? a (representative a) ≡ true
      in-own a = first-found (mutual? a) nodes a (own a)

      same : ∀ {a b} → representative a ≡ representative b → Reach a b × Reach b a
      same {a} {b} eq with mutual?-sound (in-own a) | mutual?-sound (in-own b)
      ... | ar , ra | br , rb = reach-++ ar (cast rb) , reach-++ br (cast′ ra)
        where
          cast : Reach (representative b) b → Reach (representative a) b
          cast r rewrite eq = r

          cast′ : Reach (representative a) a → Reach (representative b) a
          cast′ r rewrite eq = r

      merged : ∀ {a b} → Reach a b → Reach b a → representative a ≡ representative b
      merged {a} {b} ab ba = first-ext (mutual? a) (mutual? b) nodes a b ext (own a)
        where
          ext : ∀ n → mutual? a n ≡ mutual? b n
          ext n = bool-ext (mutual? a n) (mutual? b n)
            (λ p → let an , na = mutual?-sound p in
              mutual?-complete (reach-++ ba an) (reach-++ na ab))
            (λ p → let bn , nb = mutual?-sound p in
              mutual?-complete (reach-++ ab bn) (reach-++ nb ba))

      open Components representative same merged public
        using (inside; rejects-components; agree; components-agree)

      representative-agrees : rejects-components ≡ rejects
      representative-agrees = components-agree

  -- The block of `Example` is rejected; a block whose ⊖ arc leaves the
  -- cycle is accepted.
  module Examples where
    open Example using (Name; D; E)

    _≟_ : (a b : Name) → Dec (a ≡ b)
    D ≟ D = yes refl
    E ≟ E = yes refl
    D ≟ E = no (λ ())
    E ≟ D = no (λ ())

    names : List Name
    names = D ∷ E ∷ []

    listed : ∀ a → a ∈ names
    listed D = here
    listed E = there here

    -- `d : E → D` and `e : (D → ⊥) → E`.
    mutual-block : List (Name × Name × Occurrence)
    mutual-block = (D , E , ⊕) ∷ (E , D , ⊖) ∷ []

    mutual-rejected : Graph.rejects Name _≟_ names listed mutual-block ≡ true
    mutual-rejected = refl

    -- `d : D → D` and `e : (D → ⊥) → E`: E does not occur in D.
    outside-block : List (Name × Name × Occurrence)
    outside-block = (D , D , ⊕) ∷ (E , D , ⊖) ∷ []

    outside-accepted : Graph.rejects Name _≟_ names listed outside-block ≡ false
    outside-accepted = refl

    -- The component check gives the same two answers.
    mutual-components :
      Graph.Representative.rejects-components Name _≟_ names listed mutual-block ≡ true
    mutual-components = refl

    outside-components :
      Graph.Representative.rejects-components Name _≟_ names listed outside-block ≡ false
    outside-components = refl

------------------------------------------------------------------------
-- The six-element occurrence semiring
------------------------------------------------------------------------

-- `positivity.ml` labels the edges of upstream's occurrence graph with
-- the six occurrences of `Agda.TypeChecking.Positivity.Occurrence`
-- (decision 0588). `plus` combines alternative walks and `times` the
-- edges of one walk. Both are written here clause for clause as in
-- `positivity.ml`, whose OCaml patterns also match first to last. A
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
-- model above (`collapse`) and shows that `plus` becomes `_∨_` and,
-- away from `Unused` positions, `times` becomes `_∙_`. These are
-- specification proofs about the semiring as written here, which mirrors
-- `positivity.ml` by inspection; they are not a refinement proof of the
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

------------------------------------------------------------------------
-- Starting values, POLARITY words, and sized indices
------------------------------------------------------------------------

-- Decision 0635 gives the occurrence graph three more inputs, each a label
-- that `positivity.ml` puts on an edge before any type is read:
--
-- * the starting value of a definition's own edges (`guarding`):
--   `GuardPos` for a datatype, whose constructors guard, and `StrictPos`
--   for a record or a function. An index starts at `Mixed`, but a first
--   index of type `Size` starts as a parameter does (upstream's
--   `sizeIndex`);
-- * the occurrence of a `POLARITY` word (`occurrence_of_word`, upstream's
--   `parsePolarity`): `_` is `Unused`, `++` is `StrictPos`, `+` is
--   `JustPos`, `-` is `JustNeg`, and `*` and an unknown word are `Mixed`;
-- * after a group is checked, the stored occurrences of a datatype whose
--   first index is a covariant `Size` (`sized_occurrences`, upstream's
--   `sizePolarity`): the index becomes `JustPos` and the later indices
--   `Mixed`.
--
-- This section proves what each input does to the verdict. A starting
-- value never changes whether a walk is bad. An index makes every walk
-- through it bad, and a sized index does not. A postulate whose word is
-- `_` hides the walk, `++` keeps it as it is, and every other word makes
-- it bad. `-` under `-` is `JustPos`, which is still bad. After
-- `sizePolarity`, a walk through the size index or a later index is bad.
-- These are specification proofs about the labels as written here, which
-- mirror `positivity.ml` and `declaration_warnings.ml` by inspection; they
-- are not a refinement proof of either.
module Inputs where
  open Semiring
    using (Occ; Mixed; Just-neg; Just-pos; Strict-pos; Guard-pos; Unused;
           times; times-identity; T; tt; used; bad; ⇔ᵇ-sound; _⇔ᵇ_; _⇒_; ⇒-elim; every-sound)
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _<_)

  -- Starting values.
  data Kind : Set where
    datatype record′ function : Kind

  start : Kind → Occ
  start datatype = Guard-pos
  start record′ = Strict-pos
  start function = Strict-pos

  cong-bad : ∀ {a b} → a ≡ b → bad a ≡ bad b
  cong-bad refl = refl

  -- Under a used label, a starting value keeps the verdict.
  start-neutral : ∀ k o → T (used o) → bad (times (start k) o) ≡ bad o
  start-neutral datatype o u =
    ⇔ᵇ-sound (bad (times Guard-pos o)) (bad o)
      (⇒-elim (used o) _
        (every-sound (λ o → used o ⇒ (bad (times Guard-pos o) ⇔ᵇ bad o)) tt o) u)
  start-neutral record′ o _ = cong-bad (times-identity o)
  start-neutral function o _ = cong-bad (times-identity o)

  -- A starting value is itself good.
  start-good : ∀ k → bad (start k) ≡ false
  start-good datatype = refl
  start-good record′ = refl
  start-good function = refl

  -- Arguments of a definition.
  data Argument : Set where
    parameter index sized-index : Argument

  argument-start : Kind → Argument → Occ
  argument-start k parameter = start k
  argument-start k sized-index = start k
  argument-start k index = Mixed

  -- A sized index starts as a parameter does.
  sized-as-parameter : ∀ k → argument-start k sized-index ≡ argument-start k parameter
  sized-as-parameter k = refl

  -- Every used walk through an index is bad.
  index-bad : ∀ k o → T (used o) → bad (times (argument-start k index) o) ≡ true
  index-bad k o u =
    ⇔ᵇ-sound (bad (times Mixed o)) true
      (⇒-elim (used o) _ (every-sound (λ o → used o ⇒ (bad (times Mixed o) ⇔ᵇ true)) tt o) u)

  -- POLARITY words.
  data Word : Set where
    underscore plusplus plus′ minus star : Word
    unknown : Word

  word : Word → Occ
  word underscore = Unused
  word plusplus = Strict-pos
  word plus′ = Just-pos
  word minus = Just-neg
  word star = Mixed
  word unknown = Mixed

  -- `_` hides every walk through the argument.
  underscore-hides : ∀ o → times (word underscore) o ≡ Unused
  underscore-hides o = refl

  -- `++` keeps the walk as it is.
  plusplus-keeps : ∀ o → times (word plusplus) o ≡ o
  plusplus-keeps o = times-identity o

  -- Every other word makes a used walk bad.
  weak : Word → Bool
  weak underscore = false
  weak plusplus = false
  weak _ = true

  weak-bad : ∀ w o → T (weak w) → T (used o) → bad (times (word w) o) ≡ true
  weak-bad plus′ o _ u =
    ⇔ᵇ-sound (bad (times Just-pos o)) true
      (⇒-elim (used o) _ (every-sound (λ o → used o ⇒ (bad (times Just-pos o) ⇔ᵇ true)) tt o) u)
  weak-bad minus o _ u =
    ⇔ᵇ-sound (bad (times Just-neg o)) true
      (⇒-elim (used o) _ (every-sound (λ o → used o ⇒ (bad (times Just-neg o) ⇔ᵇ true)) tt o) u)
  weak-bad star o _ u = index-bad datatype o u
  weak-bad unknown o _ u = index-bad datatype o u

  -- An unknown word reads as `*`.
  unknown-is-star : word unknown ≡ word star
  unknown-is-star = refl

  -- `-` under `-` is `JustPos`: positive, but not strictly.
  minus-minus : times (word minus) (word minus) ≡ Just-pos
  minus-minus = refl

  minus-minus-bad : bad (times (word minus) (word minus)) ≡ true
  minus-minus-bad = refl

  -- Upstream's `sizePolarity` side effect on the stored occurrences of a
  -- datatype with `p` parameters: the index after them becomes `JustPos`
  -- and every later one `Mixed`.
  mixed-all : List Occ → List Occ
  mixed-all [] = []
  mixed-all (_ ∷ os) = Mixed ∷ mixed-all os

  sized-update : Nat → List Occ → List Occ
  sized-update _ [] = []
  sized-update zero (_ ∷ later) = Just-pos ∷ mixed-all later
  sized-update (suc p) (o ∷ os) = o ∷ sized-update p os

  length : List Occ → Nat
  length [] = zero
  length (_ ∷ os) = suc (length os)

  cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
  cong-suc refl = refl

  mixed-all-length : ∀ os → length (mixed-all os) ≡ length os
  mixed-all-length [] = refl
  mixed-all-length (_ ∷ os) = cong-suc (mixed-all-length os)

  sized-update-length : ∀ p os → length (sized-update p os) ≡ length os
  sized-update-length _ [] = refl
  sized-update-length zero (_ ∷ later) = cong-suc (mixed-all-length later)
  sized-update-length (suc p) (o ∷ os) = cong-suc (sized-update-length p os)

  -- Position lookup, with `Unused` past the end, as for an argument the
  -- stored array does not cover.
  at : List Occ → Nat → Occ
  at [] _ = Unused
  at (o ∷ _) zero = o
  at (_ ∷ os) (suc n) = at os n

  -- The parameters keep their occurrences.
  sized-keeps : ∀ p os n → T (n < p) → at (sized-update p os) n ≡ at os n
  sized-keeps p [] n _ = refl
  sized-keeps (suc p) (o ∷ os) zero _ = refl
  sized-keeps (suc p) (o ∷ os) (suc n) h = sized-keeps p os n h

  -- The size index becomes `JustPos`, so a used walk through it is bad.
  sized-index-just-pos : ∀ p os → T (used (at os p)) → at (sized-update p os) p ≡ Just-pos
  sized-index-just-pos p [] ()
  sized-index-just-pos zero (o ∷ os) _ = refl
  sized-index-just-pos (suc p) (o ∷ os) u = sized-index-just-pos p os u

  bad-through : ∀ {a} b o → a ≡ b → bad (times b o) ≡ true → bad (times a o) ≡ true
  bad-through b o refl h = h

  sized-index-bad : ∀ p os o → T (used (at os p)) → T (used o) →
    bad (times (at (sized-update p os) p) o) ≡ true
  sized-index-bad p os o u uo =
    bad-through Just-pos o (sized-index-just-pos p os u) (weak-bad plus′ o tt uo)

  -- Every later index becomes `Mixed`, so a used walk through it is bad.
  mixed-all-at : ∀ os n → T (used (at os n)) → at (mixed-all os) n ≡ Mixed
  mixed-all-at [] n ()
  mixed-all-at (_ ∷ os) zero _ = refl
  mixed-all-at (_ ∷ os) (suc n) u = mixed-all-at os n u

  later-mixed : ∀ p os n → T (used (at os (suc (p + n)))) →
    at (sized-update p os) (suc (p + n)) ≡ Mixed
  later-mixed p [] n ()
  later-mixed zero (_ ∷ later) n u = mixed-all-at later n u
  later-mixed (suc p) (o ∷ os) n u = later-mixed p os n u

  sized-later-bad : ∀ p os n o → T (used (at os (suc (p + n)))) → T (used o) →
    bad (times (at (sized-update p os) (suc (p + n))) o) ≡ true
  sized-later-bad p os n o u uo =
    bad-through Mixed o (later-mixed p os n u) (index-bad datatype o uo)

------------------------------------------------------------------------
-- Cubical occurrence sources (decision 0745)

-- Work one parameter at a time. A label summarizes the walks from one
-- source to this parameter. The enclosing use acts by multiplication.
module CubicalSources where
  open Semiring
    using (Occ; Mixed; Just-neg; Just-pos; Strict-pos; Guard-pos; Unused;
           times; plus; sum; used; bad; any; distrib; bad-plus; plus-comm; _∨ᵇ_; _∧_)
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.List using (List; []; _∷_)

  through : Occ → Occ → Bool
  through use source = bad (times use source)

  alternatives : ∀ use a b →
    through use (plus a b) ≡ (through use a ∨ᵇ through use b)
  alternatives use a b rewrite distrib use a b = bad-plus (times use a) (times use b)

  -- Both path boundaries contribute in addition to the written fields.
  -- This is the unindexed rule. The target family adds no field.
  path : Occ → Occ → Occ → Occ
  path fields l r = plus fields (plus l r)

  path-bad : ∀ use fields l r → through use (path fields l r) ≡
    (through use fields ∨ᵇ (through use l ∨ᵇ through use r))
  path-bad use fields l r
    rewrite alternatives use fields (plus l r) | alternatives use l r = refl

  swap-boundaries : ∀ fields l r → path fields l r ≡ path fields r l
  swap-boundaries fields l r rewrite plus-comm l r = refl

  -- A constructor followed by IApply retains its arguments, both
  -- endpoints and the interval expression under the enclosing use.
  applied : Occ → Occ → Occ → Occ → Occ
  applied args l r i = plus args (plus l (plus r i))

  applied-bad : ∀ use args l r i → through use (applied args l r i) ≡
    (through use args ∨ᵇ (through use l ∨ᵇ (through use r ∨ᵇ through use i)))
  applied-bad use args l r i
    rewrite alternatives use args (plus l (plus r i))
          | alternatives use l (plus r i)
          | alternatives use r i = refl

  -- Summarize a parameter in the defining module. Cubical index
  -- transport adds the index domains as generated fields.
  indexed : Bool → Occ → List Occ → Occ
  indexed false fields domains = fields
  indexed true fields domains = plus fields (sum domains)

  -- To the left of an arrow any used occurrence suffices for rejection.
  negative : ∀ o → through Just-neg o ≡ used o
  negative Mixed = refl
  negative Just-neg = refl
  negative Just-pos = refl
  negative Strict-pos = refl
  negative Guard-pos = refl
  negative Unused = refl

  negative-domains : ∀ ds → through Just-neg (sum ds) ≡ any used ds
  negative-domains [] = refl
  negative-domains (d ∷ ds)
    rewrite alternatives Just-neg d (sum ds) | negative d | negative-domains ds = refl

  no-extra : ∀ b → (b ∨ᵇ false) ≡ b
  no-extra false = refl
  no-extra true = refl

  negative-indexed : ∀ enabled fields ds →
    through Just-neg (indexed enabled fields ds) ≡
    (used fields ∨ᵇ (enabled ∧ any used ds))
  negative-indexed false fields ds rewrite no-extra (used fields) = negative fields
  negative-indexed true fields ds
    rewrite alternatives Just-neg fields (sum ds) | negative fields | negative-domains ds = refl
