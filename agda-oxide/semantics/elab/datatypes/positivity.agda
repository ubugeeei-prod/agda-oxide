{-# OPTIONS --safe --without-K #-}

module positivity where

open import Agda.Builtin.Equality using (_≡_; refl)
open import positivity_walk public
  using (Occurrence; ∅; ⊕; ⊖; _∨_; _∙_; ∨-identityˡ; ∨-identityʳ; ∨-idem;
         ∨-comm; ∨-assoc; ⊖-absorbs; ∙-absent; ∙-positive; ∙-negative;
         left-of-arrow; left-of-arrow-bad; ⊥; never-positive; _⊎_; left;
         right; Σ; _,_; _×_; Present; module Mutual; module Example)
open import positivity_graph public using (module Semiring)
open import positivity_scan public using (module Inputs; module CubicalSources)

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
-- `positivity.ml`. The order-dependent check in `positivity_walk` has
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
