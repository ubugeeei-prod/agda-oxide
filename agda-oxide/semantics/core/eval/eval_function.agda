{-# OPTIONS --safe --without-K #-}

module eval_function where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List)
open import Agda.Builtin.Maybe using (Maybe)
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import eval_bounds using (_≤_; ≤-trans)
open import eval_limits using (module TransportScope)
open import eval_faces using (module FaceSystems)
open import eval_transport using (module TransportSide; module TransportCasts)

-- Constructing a field line may keep a subtree that does not read
-- the fresh coordinate. Model the live-slot bound and rebuilding the
-- surrounding applications pointwise, including at interior points.
module FieldLine (V : Set) (size : ℕ) where
  open FaceSystems using (Position; inside)
  open TransportScope using (Live; bound; fresh)

  Env = ℕ → V
  Line = Position → V

  module _ (env : Position → Env)
           (fixed : ∀ p i → suc i ≤ size → env p i ≡ env inside i) where
    data Closes : Line → Line → Set where
      keep : (slots : List (Maybe ℕ)) (read : Env → V) →
        bound slots ≤ size →
        (∀ ρ σ → (∀ i → Live i slots → ρ i ≡ σ i) → read ρ ≡ read σ) →
        Closes (λ p → read (env p)) (λ _ → read (env inside))
      point : (coordinate : Line) → Closes coordinate coordinate
      apply : (app : V → V → V) → ∀ {f g x y} → Closes f g → Closes x y →
        Closes (λ p → app (f p) (x p)) (λ p → app (g p) (y p))

    reopen : ∀ {before after} → Closes before after → ∀ p → before p ≡ after p
    reopen (keep slots read below reads) p =
      reads (env p) (env inside) (λ i live → fixed p i (≤-trans (fresh live) below))
    reopen (point coordinate) p = refl
    reopen (apply app head arg) p rewrite reopen head p | reopen arg p = refl

    -- The filler can depend on the point. Reopen the result closure
    -- at that point before substituting its argument. This covers both
    -- a function result and a second field indexed by the first.
    along : ∀ {before after fill moved : Line} (app : V → V → V) →
      Closes before after → (∀ i → fill i ≡ moved i) →
      ∀ i → app (before i) (fill i) ≡ app (after i) (moved i)
    along app family same i rewrite reopen family i | same i = refl

-- A selected capture names the same domain line as the filler. Model
-- reopening all the captures at an arbitrary point, then supplying
-- the argument. This assumes correct abstraction of the fresh levels.
module SharedDomain (V : Set) where
  open FaceSystems using (Position)
  open import Agda.Builtin.List using ([]; _∷_)

  Line = Position → V
  data Slot : Set where
    keep : Line → Slot
    domain : Slot

  data Select (A : Line) : List Line → List Slot → Set where
    empty : Select A [] []
    skip : ∀ {f xs ys} → Select A xs ys → Select A (f ∷ xs) (keep f ∷ ys)
    share : ∀ {xs ys} → Select A xs ys → Select A (A ∷ xs) (domain ∷ ys)

  at : Position → List Line → List V
  at i [] = []
  at i (f ∷ xs) = f i ∷ at i xs

  supply : Position → V → List Slot → List V
  supply i a [] = []
  supply i a (keep f ∷ ys) = f i ∷ supply i a ys
  supply i a (domain ∷ ys) = a ∷ supply i a ys

  reopen : ∀ {A xs ys} → Select A xs ys → ∀ i → at i xs ≡ supply i (A i) ys
  reopen empty i = refl
  reopen (skip rest) i rewrite reopen rest i = refl
  reopen (share rest) i rewrite reopen rest i = refl

  result : ∀ {A xs ys} → Select A xs ys →
    (body : List V → V) (fill : Line) (i : Position) →
    body (fill i ∷ at i xs) ≡ body (fill i ∷ supply i (A i) ys)
  result chosen body fill i rewrite reopen chosen i = refl

-- Captures are consed newest first. The environment reverses them
-- and adds the point at index zero. Newer captures can be added
-- before or after a hit without changing the index of the match.
module CaptureSlot (V : Set) where
  open import Agda.Builtin.Nat using (zero)
  open import Agda.Builtin.List using ([]; _∷_)
  open import Agda.Builtin.Maybe using (nothing; just)

  read : List V → ℕ → Maybe V
  read [] _ = nothing
  read (x ∷ _) zero = just x
  read (_ ∷ xs) (suc i) = read xs i

  reverseOnto : List V → List V → List V
  reverseOnto [] ys = ys
  reverseOnto (x ∷ xs) ys = reverseOnto xs (x ∷ ys)

  offset : List V → ℕ → ℕ
  offset [] i = i
  offset (_ ∷ xs) i = offset xs (suc i)

  after : ∀ xs ys i → read (reverseOnto xs ys) (offset xs i) ≡ read ys i
  after [] ys i = refl
  after (x ∷ xs) ys i = after xs (x ∷ ys) (suc i)

  reuse : ∀ older newer x point →
    read (point ∷ reverseOnto (x ∷ older) newer) (suc (offset older zero)) ≡ just x
  reuse older newer x point = after older (x ∷ newer) zero

  -- The filler body only reads the captures after the outer variables.
  -- Drop that prefix and adjust the slot under any number of binders.
  trim : ∀ binders outer captures i →
    read (reverseOnto binders (reverseOnto outer captures))
         (offset binders (offset outer i)) ≡
    read (reverseOnto binders captures) (offset binders i)
  trim binders outer captures i
    rewrite after binders (reverseOnto outer captures) (offset outer i)
          | after outer captures i
          | after binders captures i = refl

  -- Given a sound exclusion of slot zero, the body cannot distinguish
  -- the real filler from the erased argument. The rest can include i.
  omit : (body : List V → V) →
    (∀ ρ σ → (∀ i → read ρ (suc i) ≡ read σ (suc i)) → body ρ ≡ body σ) →
    ∀ env filler erased → body (filler ∷ env) ≡ body (erased ∷ env)
  omit body independent env filler erased = independent _ _ (λ i → refl)

-- A Pi reads both universe levels outside its binder. The body reads
-- the outer slots after discounting the newly bound argument. Under
-- these three bounds, an unchanged prefix suffices for all three reads.
module PiPrefix (V : Set) where
  open TransportScope using (larger; first; second)

  Env = ℕ → V

  Agree : ℕ → Env → Env → Set
  Agree n ρ σ = ∀ i → suc i ≤ n → ρ i ≡ σ i

  Reads : ℕ → (Env → V) → Set
  Reads n f = ∀ ρ σ → Agree n ρ σ → f ρ ≡ f σ

  prefix : ∀ {d k b} {domain codomain : Env → V} {body : V → Env → V} →
    Reads d domain → Reads k codomain → (∀ x → Reads b (body x)) →
    (pi : V → V → V → V) (x : V) →
    Reads (larger b (larger d k))
          (λ ρ → pi (domain ρ) (codomain ρ) (body x ρ))
  prefix {d} {k} {b} rd rk rb pi x ρ σ agree
    rewrite rd ρ σ (λ i p → agree i (≤-trans p (≤-trans (first d k) (second b (larger d k)))))
          | rk ρ σ (λ i p → agree i (≤-trans p (≤-trans (second d k) (second b (larger d k)))))
          | rb x ρ σ (λ i p → agree i (≤-trans p (first b (larger d k))))
    = refl

-- A direct field of a record can live in a different universe from
-- the record. Model the checked parameter spine by a code in Params.
-- At a given code u the projection lands in A u, independently of any
-- earlier fields. A dependent second projection need not have this form.
module ProjectedTransport
  (a r : Level) (Params : Set)
  (R : Params → Set r) (A : Params → Set a)
  (project : (u : Params) → R u → A u)
  (tr : (B : FaceSystems.Position → Set a) (φ : Bool) →
    (φ ≡ true → ∀ q → B q ≡ B FaceSystems.at0) →
    B FaceSystems.at0 → B FaceSystems.at1)
  (rule : ∀ B φ (h : φ ≡ true) c x →
    tr B φ c x ≡ TransportCasts.back (c h FaceSystems.at1) x)
  where
  open FaceSystems using (Position; at0; at1; Point; Face; holds)
  open TransportSide Params using (Extensional; Constant; Checked; checked-constant)
  open TransportCasts using (back; cong₁)

  -- The same face that checks the record line suffices for the
  -- projected transport. Retain its extent even when it is symbolic.
  field-side : ∀ φ L → Constant φ L → ∀ p → holds p φ ≡ true →
    ∀ q → A (L p q) ≡ A (L p at0)
  field-side φ L c p h q = cong₁ A (c p h q)

  reduce : ∀ φ L → Constant φ L → ∀ p → R (L p at0) → A (L p at1)
  reduce φ L c p x =
    tr (λ q → A (L p q)) (holds p φ) (field-side φ L c p) (project (L p at0) x)

  -- Specializing the second field of a dependent pair to a constant
  -- family makes transport independent of the first field's filler.
  module ConstantFamily {b : Level} (First : Params → Set b) where
    Second : (u : Params) → First u → Set a
    Second u _ = A u

    omit-filler : ∀ φ L (c : Constant φ L) p →
      (fill : ∀ q → First (L p q)) → ∀ x →
      tr (λ q → Second (L p q) (fill q)) (holds p φ) (field-side φ L c p)
         (project (L p at0) x) ≡ reduce φ L c p x
    omit-filler φ L c p fill x = refl

  -- Projecting after a cast along the parameter equality agrees with
  -- casting the field along its own type equality.
  project-cast : ∀ {u v} (e : v ≡ u) (x : R u) →
    back (cong₁ A e) (project u x) ≡ project v (back (cong₁ R e) x)
  project-cast refl x = refl

  on-face : ∀ φ L (c : Constant φ L) p → (h : holds p φ ≡ true) →
    ∀ x → reduce φ L c p x ≡ project (L p at1) (back (cong₁ R (c p h at1)) x)
  on-face φ L c p h x
    rewrite rule (λ q → A (L p q)) (holds p φ) h
      (field-side φ L c p) (project (L p at0) x) =
    project-cast (c p h at1) x

  -- Discharge the constancy premise from checks on the consistent
  -- conjunctions of the face, including points inside the cube.
  checked-face : ∀ φ L (ext : Extensional L) (ok : Checked φ L) p →
    (h : holds p φ ≡ true) → ∀ x →
    reduce φ L (checked-constant φ L ext ok) p x ≡
    project (L p at1) (back (cong₁ R (checked-constant φ L ext ok p h at1)) x)
  checked-face φ L ext ok = on-face φ L (checked-constant φ L ext ok)

-- The motive of a unary higher inductive split follows the filler.
-- Its mapped base and walls must agree at the start of the box.
module SplitPathBox {a b : Level} (A : Set a) (B : A → Set b)
  (f : (x : A) → B x) where
  open FaceSystems using (Position; at0; at1; T)
  open TransportCasts using (back; cong₁)

  image : ∀ {x y} (e : x ≡ y) → back (cong₁ B e) (f y) ≡ f x
  image refl = refl

  module Box (φ : Bool) (u : Position → T φ → A) (base : A)
    (fill : Position → A) (start : fill at0 ≡ base)
    (on : ∀ i (o : T φ) → fill i ≡ u i o) where
    wall : (i : Position) → T φ → B (fill i)
    wall i o = back (cong₁ B (on i o)) (f (u i o))

    bottom : B (fill at0)
    bottom = back (cong₁ B start) (f base)

    agrees : (o : T φ) → wall at0 o ≡ bottom
    agrees o rewrite image (on at0 o) | image start = refl

    lid : (o : T φ) → wall at1 o ≡ f (fill at1)
    lid o = image (on at1 o)

-- The function rule. The domain and codomain have independent fixed
-- levels. The backward filler uses trA and the result uses trB.
-- Each operation transports along a line of types over one
-- point of the context, where the face φ either holds or not. Its side
-- condition asks the line to be constant where φ holds, and rule (1)
-- returns the argument there, cast along that equality. A line is a
-- family over the three positions of an interval variable; `_∨ₚ_` and
-- `~ₚ_` are the Kleene operations on them.
module TransportFunction
  (a b : Level)
  (trA : (A : FaceSystems.Position → Set a) (φ : Bool) →
    (φ ≡ true → ∀ q → A q ≡ A FaceSystems.at0) →
    A FaceSystems.at0 → A FaceSystems.at1)
  (rule-A : ∀ A φ (h : φ ≡ true) c x →
    trA A φ c x ≡ TransportCasts.back (c h FaceSystems.at1) x)
  (trB : (B : FaceSystems.Position → Set b) (φ : Bool) →
    (φ ≡ true → ∀ q → B q ≡ B FaceSystems.at0) →
    B FaceSystems.at0 → B FaceSystems.at1)
  (rule-B : ∀ B φ (h : φ ≡ true) c y →
    trB B φ c y ≡ TransportCasts.back (c h FaceSystems.at1) y)
  where
  open FaceSystems using (Position; at0; at1; inside; is1; or)
  open TransportCasts using (back; cong₁; trans₁; sym₁; subst)

  infixr 5 _∨ₚ_

  _∨ₚ_ : Position → Position → Position
  q ∨ₚ at0 = q
  q ∨ₚ at1 = at1
  at0 ∨ₚ inside = inside
  at1 ∨ₚ inside = at1
  inside ∨ₚ inside = inside

  ~ₚ_ : Position → Position
  ~ₚ at0 = at1
  ~ₚ at1 = at0
  ~ₚ inside = inside

  at1-∨ : ∀ q → at1 ∨ₚ q ≡ at1
  at1-∨ at0 = refl
  at1-∨ at1 = refl
  at1-∨ inside = refl

  at0-∨ : ∀ q → at0 ∨ₚ q ≡ q
  at0-∨ at0 = refl
  at0-∨ at1 = refl
  at0-∨ inside = refl

  Side : ∀ {l} → (Position → Set l) → Bool → Set (lsuc l)
  Side A φ = φ ≡ true → ∀ q → A q ≡ A at0

  -- v i = transp (λ j → A (i ∨ ~ j)) (φ ∨ i) u. Its line runs from
  -- A (i ∨ i1) = A i1, the type of u, to A (i ∨ i0) = A i, and its side
  -- condition holds on φ ∨ i: on φ because A is constant there, and at
  -- i = i1 because the line is A i1 throughout.
  inner : ∀ (A : Position → Set a) φ → Side A φ →
    ∀ i → Side (λ j → A (i ∨ₚ ~ₚ j)) (or (is1 i) φ)
  inner A φ c at1 h q = cong₁ A (at1-∨ (~ₚ q))
  inner A φ c at0 h q = trans₁ (c h (at0 ∨ₚ ~ₚ q)) (sym₁ (c h at1))
  inner A φ c inside h q = trans₁ (c h (inside ∨ₚ ~ₚ q)) (sym₁ (c h at1))

  v : ∀ A φ → Side A φ → A at1 → (i : Position) → A i
  v A φ c u i = trA (λ j → A (i ∨ₚ ~ₚ j)) (or (is1 i) φ) (inner A φ c i) u

  -- At i1 the face holds and v is u, so the result lands in B i1 u.
  v-end : ∀ A φ c u → v A φ c u at1 ≡ u
  v-end A φ c u = rule-A (λ j → A (at1 ∨ₚ ~ₚ j)) true refl (inner A φ c at1) u

  -- At i0 the face is φ and the line runs backwards along A, so v i0 is
  -- f's argument type.
  v-start-face : ∀ φ → or (is1 at0) φ ≡ φ
  v-start-face φ = refl

  v-start-line : ∀ j → at0 ∨ₚ ~ₚ j ≡ ~ₚ j
  v-start-line j = at0-∨ (~ₚ j)

  Pi : (A : Position → Set a) → ((q : Position) → A q → Set b) → Position → Set (a ⊔ b)
  Pi A B q = (x : A q) → B q x

  -- transp (λ i → (x : A i) → B i x) φ f u
  --   = transp (λ i → B i (v i)) φ (f (v i0)), cast along v i1 = u.
  -- The outer side condition is an input: on φ the line λ i → B i (v i)
  -- must be constant.
  pi-rule : ∀ A B φ (c : Side A φ) →
    (∀ u → Side (λ i → B i (v A φ c u i)) φ) → Pi A B at0 → Pi A B at1
  pi-rule A B φ c outer f u =
    subst (B at1) (v-end A φ c u)
      (trB (λ i → B i (v A φ c u i)) φ (outer u) (f (v A φ c u at0)))

  -- When the result ignores the argument, one preparation of A and B
  -- suffices for every face, base and input. Only the backward filler
  -- at the initial point and the application depend on this call.
  constant-subst : ∀ {X : Set a} {Y : Set b} {x y : X} (p : x ≡ y) (z : Y) →
    subst (λ _ → Y) p z ≡ z
  constant-subst refl z = refl

  independent-result : ∀ (A : Position → Set a) (B : Position → Set b)
    φ (c : Side A φ) (d : Side B φ) (f : A at0 → B at0) (u : A at1) →
    pi-rule A (λ i _ → B i) φ c (λ _ → d) f u ≡
      trB B φ d (f (v A φ c u at0))
  independent-result A B φ c d f u = constant-subst (v-end A φ c u)
    (trB B φ d (f (v A φ c u at0)))

  -- Off φ the outer side condition is empty.
  off-face : ∀ {l} (L : Position → Set l) → Side L false
  off-face L ()

  -- On φ the implementation's side condition is a judgmental equality, so
  -- A is the constant line λ _ → T. Then v is u at every position, the
  -- outer line is constant, and the function rule returns f: rule (3)
  -- agrees with rule (1) on the function type, so substituting i1 for φ
  -- after rule (3) fired gives what rule (1) gives.
  constant-side : ∀ {l} (T : Set l) → Side (λ _ → T) true
  constant-side T h q = refl

  v-constant : ∀ T u i → v (λ _ → T) true (constant-side T) u i ≡ u
  v-constant T u at0 = rule-A (λ _ → T) true refl _ u
  v-constant T u at1 = rule-A (λ _ → T) true refl _ u
  v-constant T u inside = rule-A (λ _ → T) true refl _ u

  cong : ∀ {l m} {X : Set l} {Y : Set m} (g : X → Y) {x y : X} → x ≡ y → g x ≡ g y
  cong g refl = refl

  trans : ∀ {l} {X : Set l} {x y z : X} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  reverse : ∀ {l} {X : Set l} {x y : X} → x ≡ y → y ≡ x
  reverse refl = refl

  outer-constant : ∀ (T : Set a) (S : T → Set b) u →
    Side (λ i → S (v (λ _ → T) true (constant-side T) u i)) true
  outer-constant T S u h q =
    cong₁ S (trans (v-constant T u q) (reverse (v-constant T u at0)))

  cast-back : ∀ {T : Set a} (S : T → Set b) {x y u : T} (f : (t : T) → S t)
    (e0 : x ≡ u) (e1 : y ≡ u) →
    subst S e1 (back (cong₁ S (trans e1 (reverse e0))) (f x)) ≡ f u
  cast-back S f refl refl = refl

  pi-on-face : ∀ (T : Set a) (S : T → Set b) (f : (x : T) → S x) u →
    pi-rule (λ _ → T) (λ _ → S) true (constant-side T) (outer-constant T S) f u ≡ f u
  pi-on-face T S f u =
    trans
      (cong (subst S (v-end (λ _ → T) true (constant-side T) u))
        (rule-B (λ i → S (v (λ _ → T) true (constant-side T) u i)) true refl
          (outer-constant T S u) (f (v (λ _ → T) true (constant-side T) u at0))))
      (cast-back S f (v-constant T u at0) (v-end (λ _ → T) true (constant-side T) u))

  -- Rule (2) on the parts gives rule (2) on a function type between
  -- them: on a constant line with a constant codomain, the function rule
  -- returns f whatever φ is. agx does not apply rule (2) to function
  -- types directly; this shows that doing so would agree with rule (3).
  subst-constant : ∀ {X : Set a} (Y : Set b) {x y : X} (e : x ≡ y) (z : Y) →
    subst (λ _ → Y) e z ≡ z
  subst-constant Y refl z = refl

  -- For an arrow the final cast disappears even when both lines vary.
  -- The backward domain filler and forward codomain transport remain.
  pi-arrow : ∀ (A : Position → Set a) (B : Position → Set b) φ
    (c : Side A φ) (d : Side B φ) (f : A at0 → B at0) u →
    pi-rule A (λ i _ → B i) φ c (λ _ → d) f u ≡
    trB B φ d (f (v A φ c u at0))
  pi-arrow A B φ c d f u = subst-constant (B at1) (v-end A φ c u) _

  pi-constant : ∀ T S φ (cT : Side (λ _ → T) φ) (cS : Side (λ _ → S) φ) →
    (∀ ψ c x → trA (λ _ → T) ψ c x ≡ x) → (∀ c y → trB (λ _ → S) φ c y ≡ y) →
    ∀ f u → pi-rule (λ _ → T) (λ _ _ → S) φ cT (λ _ → cS) f u ≡ f u
  pi-constant T S φ cT cS two-T two-S f u =
    trans (pi-arrow (λ _ → T) (λ _ → S) φ cT cS f u)
      (trans (two-S cS (f (v (λ _ → T) φ cT u at0)))
        (cong f (two-T φ (inner (λ _ → T) φ cT at0) u)))

  -- The first field of an eta record may be a function with a later
  -- dependent law. Observing its action needs no equality of laws or
  -- function extensionality, even when both argument and result vary.
  module EtaField {r : Level} (A : Position → Set a) (B : Position → Set b)
    (Law : (i : Position) → (A i → B i) → Set r)
    (φ : Bool) (c : Side A φ) (d : Side B φ) where
    record Package (i : Position) : Set (a ⊔ b ⊔ r) where
      constructor pack
      field
        action : A i → B i
        law : Law i action

    moved : Package at0 → A at1 → B at1
    moved p = pi-rule A (λ i _ → B i) φ c (λ _ → d) (Package.action p)

    assemble : (p : Package at0) → Law at1 (moved p) → Package at1
    assemble p proof = pack (moved p) proof

    pointwise : ∀ p proof u →
      Package.action (assemble p proof) u ≡
      trB B φ d (Package.action p (v A φ c u at0))
    pointwise p proof u = pi-arrow A B φ c d (Package.action p) u

    independent : ∀ p q → (∀ x → Package.action p x ≡ Package.action q x) →
      ∀ lp lq u → Package.action (assemble p lp) u ≡ Package.action (assemble q lq) u
    independent p q same lp lq u =
      trans (pointwise p lp u)
        (trans (cong (trB B φ d) (same (v A φ c u at0)))
               (reverse (pointwise q lq u)))

  -- A named second family may unfold to a constant in its first field.
  -- Retain the original extent and its side proof. The first filler
  -- need only start propositionally at the first projection.
  module NamedFamily (A : Position → Set a) (B : Position → Set b) where
    open import Agda.Builtin.Sigma using (Σ; fst; snd)

    Family : Set (a ⊔ lsuc b)
    Family = (i : Position) → A i → Set b

    constant : Family
    constant i _ = B i

    module Along (fill : (i : Position) → A i) (φ : Bool) where
      line : Family → Position → Set b
      line F i = F i (fill i)

      dependent : ∀ F (p : Σ (A at0) (F at0)) →
        fst p ≡ fill at0 → Side (line F) φ → line F at1
      dependent F p start c =
        trB (line F) φ c (subst (F at0) start (snd p))

      omit : ∀ F (unfold : F ≡ constant) (p : Σ (A at0) (F at0))
        (start : fst p ≡ fill at0) (c : Side B φ) →
        subst (λ H → line H at1) unfold
          (dependent F p start (subst (λ H → Side (line H) φ) (reverse unfold) c))
        ≡ trB B φ c (subst (λ H → H at0 (fst p)) unfold (snd p))
      omit .constant refl p start c =
        cong (trB B φ c) (subst-constant (B at0) start (snd p))
