{-# OPTIONS --safe --without-K #-}

module eval_transport where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.List using (List; []; _∷_)
open import eval_bounds using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans; sym)
open import eval_faces using (module FaceSystems)
open import eval_clauses using (module FaceClauses)
open import eval_limits using (module TransportScope)
open import eval_operands using (module CaseBindPrefix)

----------------------------------------------------------------------
-- Transport: the side condition of `transp A φ a` and the function rule
-- of eval.ml's `transport`, over the vertex model of faces in
-- `FaceSystems`. A specification proof about the rules, not about
-- eval.ml.
module TransportSide (V : Set) where
  open FaceSystems using (Position; at0; at1; inside; Point; Face; holds; is0; is1; and)
  open FaceClauses using
    (Lit; lo; hi; sat; dnf; dnf-complete; witness; consistent; sat-consistent;
     _∈ˡ_; ==-sound; and-left; and-right; trans)
  open import Agda.Builtin.Nat using (_==_)

  -- Checking a conjunction refines the context: each literal sends its
  -- variable to an endpoint.
  update : ℕ → Position → Point → Point
  update i q p n with n == i
  ... | true = q
  ... | false = p n

  refine : List Lit → Point → Point
  refine [] p = p
  refine (lo i ∷ σ) p = update i at0 (refine σ p)
  refine (hi i ∷ σ) p = update i at1 (refine σ p)

  is0-at0 : ∀ q → is0 q ≡ true → q ≡ at0
  is0-at0 at0 _ = refl
  is0-at0 at1 ()
  is0-at0 inside ()

  is1-at1 : ∀ q → is1 q ≡ true → q ≡ at1
  is1-at1 at1 _ = refl
  is1-at1 at0 ()
  is1-at1 inside ()

  -- At a point that satisfies a conjunction, refining by it changes nothing.
  updated : ∀ (i : ℕ) (q : Position) {p′ : Point} (p : Point) (n : ℕ) → p i ≡ q → (∀ m → p′ m ≡ p m) → update i q p′ n ≡ p n
  updated i q p n e r with n == i in c
  ... | true with ==-sound n i c
  ...   | refl = sym e
  updated i q p n e r | false = r n

  sat-refine : ∀ σ p → sat p σ ≡ true → ∀ n → refine σ p n ≡ p n
  sat-refine [] p s n = refl
  sat-refine (lo i ∷ σ) p s n =
    updated i at0 {refine σ p} p n (is0-at0 (p i) (and-left _ _ s)) (sat-refine σ p (and-right _ _ s))
  sat-refine (hi i ∷ σ) p s n =
    updated i at1 {refine σ p} p n (is1-at1 (p i) (and-left _ _ s)) (sat-refine σ p (and-right _ _ s))

  -- A line of types in a context: its value at a point of the context and
  -- a position of the line variable.
  Line : Set
  Line = Point → Position → V

  Extensional : Line → Set
  Extensional A = ∀ {p p′} → (∀ n → p n ≡ p′ n) → ∀ q → A p q ≡ A p′ q

  -- What rule (1) needs: wherever φ holds, the line is constant.
  Constant : Face → Line → Set
  Constant φ A = ∀ p → holds p φ ≡ true → ∀ q → A p q ≡ A p at0

  -- What expression.ml checks: under each consistent conjunction of φ's
  -- normal form, with the context refined, A at a fresh position is A i0.
  Checked : Face → Line → Set
  Checked φ A = ∀ {σ} → σ ∈ˡ dnf φ → consistent σ ≡ true →
    ∀ p q → A (refine σ p) q ≡ A (refine σ p) at0

  checked-constant : ∀ φ A → Extensional A → Checked φ A → Constant φ A
  checked-constant φ A ext checked p h q with dnf-complete φ p h
  ... | witness σ m s =
    trans (sym (ext same q))
      (trans (checked m (sat-consistent p σ s) p q) (ext same at0))
    where
      same = sat-refine σ p s

  -- The converse direction is not needed for soundness: checking more
  -- points than φ's can only refuse more lines.

-- Casts along equal types, for the rules below.
module TransportCasts where
  back : ∀ {a} {X Y : Set a} → X ≡ Y → Y → X
  back refl y = y

  cong₁ : ∀ {a b} {X : Set a} (F : X → Set b) {x y : X} → x ≡ y → F x ≡ F y
  cong₁ F refl = refl

  trans₁ : ∀ {a} {X Y Z : Set a} → X ≡ Y → Y ≡ Z → X ≡ Z
  trans₁ refl q = q

  sym₁ : ∀ {a} {X Y : Set a} → X ≡ Y → Y ≡ X
  sym₁ refl = refl

  subst : ∀ {a b} {X : Set a} (F : X → Set b) {x y : X} → x ≡ y → F x → F y
  subst F refl z = z

-- A partial union on (~ i) and i uses only one branch at each endpoint.
-- Model a branch as a function of its explicit coordinate and a level
-- environment. Its other reads must come from the opened family's live
-- values or directly from levels below the fresh one.
module GlueEndpoints (V Pair E : Set) (project : Pair → E)
                     (slots : List (Maybe ℕ)) where
  open FaceSystems using (Position; inside; at0; at1; is0; is1; T; or; pick)
  open TransportScope using (Live; bound; fresh)

  data Covered (i : ℕ) : Set where
    inherited : Live i slots → Covered i
    earlier : suc i ≤ bound slots → Covered i

  below : ∀ {i} → Covered i → suc i ≤ bound slots
  below (inherited live) = fresh live
  below (earlier lt) = lt

  Env = ℕ → V
  Branch = Position → Env → Pair

  Reads : Branch → Set
  Reads b = ∀ p ρ σ → (∀ i → Covered i → ρ i ≡ σ i) →
            b p ρ ≡ b p σ

  module _ (env : Position → Env)
           (fixed : ∀ p i → suc i ≤ bound slots → env p i ≡ env inside i)
           (left right : Branch) where
    -- A captured type or level reads only the fixed part of the
    -- environment. Its value is available at every point of the base.
    constant : (base : Env → V) →
      (∀ ρ σ → (∀ i → Covered i → ρ i ≡ σ i) → base ρ ≡ base σ) →
      ∀ p → base (env p) ≡ base (env inside)
    constant base reads p = reads (env p) (env inside)
      (λ i ok → fixed p i (below ok))

    readback : ∀ p → T (or (is0 p) (is1 p)) → E
    readback p t = project
      (pick (is0 p) (is1 p) (λ _ → left p (env p)) (λ _ → right p (env p)) t)

    source : Reads left → ∀ t → readback at0 t ≡ project (left at0 (env inside))
    source reads t rewrite reads at0 (env at0) (env inside)
      (λ i ok → fixed at0 i (below ok)) = refl

    target : Reads right → ∀ t → readback at1 t ≡ project (right at1 (env inside))
    target reads t rewrite reads at1 (env at1) (env inside)
      (λ i ok → fixed at1 i (below ok)) = refl

-- A composition wall opens a coordinate and then a proof argument.
-- At quotation depth size + 2, a level x has index suc size - x.
-- The face bound f is one more than the largest level in the face.
-- The two new slots occupy 0 and 1, even when a face variable was
-- absent from the captured environment.
module SuccessorWall where
  open TransportScope using (larger; first; second; bound; Live; fresh)

  size : ℕ → List (Maybe ℕ) → ℕ
  size f xs = larger f (bound xs)

  proof-slot : ∀ n → suc n - suc n ≡ 0
  proof-slot zero = refl
  proof-slot (suc n) = proof-slot n

  coordinate-slot : ∀ n → suc n - n ≡ 1
  coordinate-slot zero = refl
  coordinate-slot (suc n) = coordinate-slot n

  older : ∀ x n → suc x ≤ n → 2 ≤ suc n - x
  older zero (suc n) _ = s≤s (s≤s z≤n)
  older (suc x) (suc n) (s≤s p) = older x n p

  face : ∀ f x xs → suc x ≤ f → 2 ≤ suc (size f xs) - x
  face f x xs below = older x (size f xs) (≤-trans below (first f (bound xs)))

  captured : ∀ f x xs → Live x xs → 2 ≤ suc (size f xs) - x
  captured f x xs live = older x (size f xs)
    (≤-trans (fresh live) (second f (bound xs)))

  -- Removing the shared head preserves the compatibility required
  -- of each wall with the base of the smaller composition.
  peel : ∀ {x y} → suc x ≡ suc y → x ≡ y
  peel refl = refl

  compatible : (base : ℕ) (wall : Bool → ℕ)
             → (∀ side → suc (wall side) ≡ suc base)
             → ∀ side → wall side ≡ base
  compatible base wall agrees side = peel (agrees side)

-- Agda's compData returns a literal base when every component of the
-- system reads that literal. The evaluator reads each leaf of nested
-- partial unions at a fresh coordinate and proof. A component selects
-- one leaf, so the leaf check holds exactly when every component reads
-- the base. A nonzero literal wall read in constructor form is the
-- successor of its predecessor.
module LiteralWalls where
  open import Agda.Builtin.Nat using (_==_)

  data System : Set where
    leaf : ℕ → System
    union : System → System → System

  data Component : System → Set where
    here : ∀ {n} → Component (leaf n)
    left : ∀ {l r} → Component l → Component (union l r)
    right : ∀ {l r} → Component r → Component (union l r)

  read : ∀ {s} → Component s → ℕ
  read (here {n}) = n
  read (left c) = read c
  read (right c) = read c

  both : Bool → Bool → Bool
  both true b = b
  both false _ = false

  walls : ℕ → System → Bool
  walls n (leaf m) = n == m
  walls n (union l r) = both (walls n l) (walls n r)

  same : ∀ n m → (n == m) ≡ true → m ≡ n
  same zero zero _ = refl
  same (suc n) (suc m) p with same n m p
  ... | refl = refl

  reflexive : ∀ n → (n == n) ≡ true
  reflexive zero = refl
  reflexive (suc n) = reflexive n

  first : ∀ a b → both a b ≡ true → a ≡ true
  first true _ _ = refl

  second : ∀ a b → both a b ≡ true → b ≡ true
  second true _ p = p

  sound : ∀ n s → walls n s ≡ true → (c : Component s) → read c ≡ n
  sound n (leaf m) p here = same n m p
  sound n (union l r) p (left c) = sound n l (first (walls n l) _ p) c
  sound n (union l r) p (right c) = sound n r (second (walls n l) _ p) c

  complete : ∀ n s → ((c : Component s) → read c ≡ n) → walls n s ≡ true
  complete n (leaf m) every with every here
  ... | refl = reflexive n
  complete n (union l r) every
    rewrite complete n l (λ c → every (left c)) =
      complete n r (λ c → every (right c))

  constructor-form : ∀ n → suc (suc n - 1) ≡ suc n
  constructor-form n = refl

-- For a body known to produce an applied record, transport keeps its
-- original arguments and any face blocker. Show that the supplied spine
-- and the fresh point reach that body with no leftover eliminations.
module RecordTransport (V Result : Set)
  (body : List V → V) (transport : V → Result) (stuck : Result)
  (record-head : ∀ env → transport (body env) ≡ stuck) where
  open CaseBindPrefix V using (Stop; stop; single; paired; agrees)

  observe : Stop → Maybe Result
  observe (stop zero env _ []) = just (transport (body env))
  observe _ = nothing

  binders : List V → ℕ
  binders [] = suc zero
  binders (_ ∷ xs) = suc (binders xs)

  supply : List V → V → List V
  supply [] i = i ∷ []
  supply (x ∷ xs) i = x ∷ supply xs i

  exact : ∀ xs env n i →
    observe (single (binders xs) env n (supply xs i)) ≡ just stuck
  exact [] env n i rewrite record-head (i ∷ env) = refl
  exact (x ∷ xs) env n i = exact xs (x ∷ env) (suc n) i

  suspend : ∀ xs env n i →
    observe (paired (binders xs) env n (supply xs i)) ≡ just stuck
  suspend xs env n i rewrite agrees (binders xs) env n (supply xs i) =
    exact xs env n i

-- The projection and field number must select the same field.
-- Model the result of checking the record head and its application spine.
-- Only a defined, unsealed eta record with a complete application spine
-- can supply a table. A missing parameter entry means the telescope
-- did not expose a Set universe at that slot.
module TransportSelection (Line : Set) where
  open import Agda.Builtin.Nat using (_==_)
  open FaceClauses using (==-sound)

  data Parameter : Set where
    in-set : (level type : Line) → Parameter

  data Field : Set where
    dependent : Field
    independent : (projection : ℕ) → Parameter → Field
    direct : (projection slot : ℕ) → Field

  data Head : Set where
    blocked : Head
    table : List Field → List (Maybe Parameter) → Head

  lookup : ∀ {X : Set} → List X → ℕ → Maybe X
  lookup [] i = nothing
  lookup (x ∷ xs) zero = just x
  lookup (x ∷ xs) (suc i) = lookup xs i

  select : Head → ℕ → ℕ → Maybe Parameter
  select blocked i name = nothing
  select (table fs ps) i name with lookup fs i
  ... | nothing = nothing
  ... | just dependent = nothing
  ... | just (independent f p) with f == name
  ...   | false = nothing
  ...   | true = just p
  select (table fs ps) i name | just (direct f slot) with f == name
  ...   | false = nothing
  ...   | true with lookup ps slot
  ...     | nothing = nothing
  ...     | just result = result

  -- The level and type come from the same field or parameter.
  data Selected : Head → ℕ → ℕ → Parameter → Set where
    computed : ∀ {fs ps i name p} →
      lookup fs i ≡ just (independent name p) →
      Selected (table fs ps) i name p
    found : ∀ {fs ps i name slot p} →
      lookup fs i ≡ just (direct name slot) →
      lookup ps slot ≡ just (just p) →
      Selected (table fs ps) i name p

  selected : ∀ head i name p → select head i name ≡ just p → Selected head i name p
  selected blocked i name p ()
  selected (table fs ps) i name p ok with lookup fs i in entry
  selected (table fs ps) i name p () | nothing
  selected (table fs ps) i name p () | just dependent
  ... | just (independent f q) with f == name in matches
  selected (table fs ps) i name p () | just (independent f q) | false
  ... | true with ==-sound f name matches
  ...   | refl with ok
  ...     | refl = computed entry
  selected (table fs ps) i name p ok | just (direct f slot) with f == name in matches
  selected (table fs ps) i name p () | just (direct f slot) | false
  ... | true with ==-sound f name matches
  ...   | refl with lookup ps slot in argument
  selected (table fs ps) i .f p () | just (direct f slot) | true | refl | nothing
  ... | just result with ok
  ...   | refl = found entry argument

  -- The second field may select the first parameter. The field index
  -- alone cannot determine the transport level or validate a projection.
  example-head : Line → Line → Head
  example-head l t = table (dependent ∷ direct 9 0 ∷ []) (just (in-set l t) ∷ [])

  second-field : ∀ l t → select (example-head l t) 1 9 ≡ just (in-set l t)
  second-field l t = refl

  wrong-projection : ∀ l t → select (example-head l t) 1 8 ≡ nothing
  wrong-projection l t = refl

  needs-filler : ∀ l t name → select (example-head l t) 0 name ≡ nothing
  needs-filler l t name = refl

  unknown-sort : select (table (direct 9 0 ∷ []) (nothing ∷ [])) 0 9 ≡ nothing
  unknown-sort = refl

  applied-field : ∀ l t →
    select (table (independent 8 (in-set l t) ∷ []) []) 0 8 ≡ just (in-set l t)
  applied-field l t = refl

  wrong-applied-field : ∀ l t →
    select (table (independent 8 (in-set l t) ∷ []) []) 0 9 ≡ nothing
  wrong-applied-field l t = refl

-- A recursive constructor field repeats the datatype's parameters.
-- Read its application spine from the outside in, newest argument first.
module PointParameters (V : Set) where
  open import Agda.Builtin.Nat using (_==_)
  open FaceClauses using (==-sound)
  open TransportSelection V using (lookup)

  original : ℕ → ℕ → List ℕ → Bool
  original offset zero [] = true
  original offset (suc n) (i ∷ is) with i == offset
  ... | true = original (suc offset) n is
  ... | false = false
  original _ _ _ = false

  read : List V → List ℕ → List (Maybe V)
  read ρ [] = []
  read ρ (i ∷ is) = lookup ρ i ∷ read ρ is

  slots : List V → ℕ → ℕ → List (Maybe V)
  slots ρ offset zero = []
  slots ρ offset (suc n) = lookup ρ offset ∷ slots ρ (suc offset) n

  ordered : ∀ ρ offset n is → original offset n is ≡ true →
    read ρ is ≡ slots ρ offset n
  ordered ρ offset zero [] ok = refl
  ordered ρ offset zero (_ ∷ _) ()
  ordered ρ offset (suc n) [] ()
  ordered ρ offset (suc n) (i ∷ is) ok with i == offset in test
  ordered ρ offset (suc n) (i ∷ is) () | false
  ... | true with ==-sound i offset test
  ...   | refl rewrite ordered ρ (suc i) n is ok = refl

  skip : ∀ x ρ i n → slots (x ∷ ρ) (suc i) n ≡ slots ρ i n
  skip x ρ i zero = refl
  skip x ρ i (suc n) rewrite skip x ρ (suc i) n = refl

  -- The second domain skips one field. The result skips two.
  same : ∀ x y ρ n tail result →
    original 1 n tail ≡ true → original 2 n result ≡ true →
    read (x ∷ ρ) tail ≡ read (y ∷ x ∷ ρ) result
  same x y ρ n tail result t r
    rewrite ordered (x ∷ ρ) 1 n tail t
          | ordered (y ∷ x ∷ ρ) 2 n result r
          | skip y (x ∷ ρ) 1 n = refl

  swapped : original 1 2 (2 ∷ 1 ∷ []) ≡ false
  swapped = refl

-- A checked Pi is visible under a bounded spine of beta redexes.
-- Applications may supply arbitrary values depending on the environment.
-- A successful inspection does not need to evaluate any of them.
module DelayedBinder (Value Binder : Set) where
  data Head : Set where
    known : Binder → Head
    bind : Head → Head
    apply : Head → (List Value → Value) → Head
    other : (List Value → List Value → Maybe Binder) → Head

  inspect : ℕ → Head → ℕ → Maybe Binder
  inspect zero h n = nothing
  inspect (suc fuel) (known b) zero = just b
  inspect (suc fuel) (bind h) (suc n) = inspect fuel h n
  inspect (suc fuel) (apply h x) n = inspect fuel h (suc n)
  inspect (suc fuel) _ _ = nothing

  run : Head → List Value → List Value → Maybe Binder
  run (known b) env [] = just b
  run (known b) env (_ ∷ _) = nothing
  run (bind h) env [] = nothing
  run (bind h) env (x ∷ xs) = run h (x ∷ env) xs
  run (apply h x) env xs = run h env (x env ∷ xs)
  run (other read) env xs = read env xs

  count : List Value → ℕ
  count [] = zero
  count (x ∷ xs) = suc (count xs)

  sound : ∀ fuel h env xs {b} → inspect fuel h (count xs) ≡ just b →
    run h env xs ≡ just b
  sound zero h env xs ()
  sound (suc fuel) (known b) env [] ok = ok
  sound (suc fuel) (known b) env (_ ∷ _) ()
  sound (suc fuel) (bind h) env [] ()
  sound (suc fuel) (bind h) env (x ∷ xs) = sound fuel h (x ∷ env) xs
  sound (suc fuel) (apply h x) env xs = sound fuel h env (x env ∷ xs)
  sound (suc fuel) (other read) env xs ()
