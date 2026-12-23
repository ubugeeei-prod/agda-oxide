{-# OPTIONS --safe --without-K #-}

module unify_spines where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- The relation binder occupies index zero. An outer application supplies
-- the point at one. The saved receiver was read from the original list,
-- before either binder. The kernel separately bounds indices at 32.
module RelationCaptures (A : Set) where
  lookup : List A → ℕ → Maybe A
  lookup []       i       = nothing
  lookup (a ∷ xs) zero    = just a
  lookup (a ∷ xs) (suc i) = lookup xs i

  capture : List A → ℕ → Maybe A
  capture env zero    = nothing
  capture env (suc i) = lookup env i

  module Opening (point : A) (env : List A) (k : ℕ) (receiver : A)
                 (checked : lookup env k ≡ just receiver) where
    read : (i : ℕ) → Maybe (i ≡ suc (suc k)) → Maybe A
    read .(suc (suc k)) (just refl) = just receiver
    read zero           nothing     = nothing
    read (suc zero)     nothing     = just point
    read (suc (suc i))  nothing     = lookup env i

    agrees : ∀ i hit → capture (point ∷ env) i ≡ read i hit
    agrees .(suc (suc k)) (just refl) = checked
    agrees zero           nothing     = refl
    agrees (suc zero)     nothing     = refl
    agrees (suc (suc i))  nothing     = refl

  -- Reusing one index for both unextended lists requires agreement of
  -- their receiver positions. The two trailing arguments can differ.
  module Paired (point receiver : A) (xs ys : List A) (k j : ℕ)
                (left  : lookup xs k ≡ just receiver)
                (right : lookup ys j ≡ just receiver)
                (test : Maybe A → Maybe A → Bool) where
    module L = Opening point xs k receiver left
    module R = Opening point ys j receiver right

    ordinary : ℕ → ℕ → Bool
    ordinary x y = test (capture (point ∷ xs) x) (capture (point ∷ ys) y)

    separate : ∀ x y → ordinary x y ≡ test (L.read x nothing) (R.read y nothing)
    separate x y rewrite L.agrees x nothing | R.agrees y nothing = refl

    transfer : k ≡ j → ∀ y → Maybe (y ≡ suc (suc k)) → Maybe (y ≡ suc (suc j))
    transfer eq y nothing = nothing
    transfer eq .(suc (suc k)) (just refl) = just (shift eq)
      where
      shift : ∀ {a b} → a ≡ b → suc (suc a) ≡ suc (suc b)
      shift refl = refl

    shared : ∀ eq x y hit₁ hit₂ →
      ordinary x y ≡ test (L.read x hit₁) (R.read y (transfer eq y hit₂))
    shared eq x y hit₁ hit₂
      rewrite L.agrees x hit₁ | R.agrees y (transfer eq y hit₂) = refl

-- A substitution with an extra entry computes to the original
-- constructor action under a consumer that is opaque at the use site.
module SubstitutionConversion where
  data Tree : Set where
    var : ℕ → Tree

  cons : (ℕ → Tree) → Tree → ℕ → Tree
  cons f t zero = t
  cons f t (suc n) = f n

  tail : (ℕ → Tree) → ℕ → Tree
  tail f n = f (suc n)

  opaque
    observe : ℕ → (ℕ → Tree) → Tree
    observe n f = f n

  drop : ∀ n t → observe n (tail (cons var t)) ≡ observe n var
  drop n t = refl

  -- The second component can be inferred from the outer context even
  -- when a section is applied at two different sealed expressions.
  opaque
    wrap : ℕ → ℕ
    wrap n = n

    alternate : ℕ → ℕ
    alternate n = n

    same : ∀ n → wrap n ≡ alternate n
    same n = refl

  data Pair : Set where
    pair : ℕ → ℕ → Pair

  map : (f : ℕ → Pair) {x y : ℕ} → x ≡ y → f x ≡ f y
  map f refl = refl

  keep : ∀ x n → pair (wrap x) n ≡ pair (alternate x) n
  keep x n = map (λ y → pair y _) (same x)

-- The first field determines the hidden index. Comparing the remaining
-- fields then amounts to applying the same code to that solved argument.
module SolvedCapture where
  data Tree : Set where
    leaf : ℕ → Tree
    fork : Tree → Tree → Tree
  build : ℕ → ℕ → Tree
  build zero x = leaf x
  build (suc n) x = fork (build n x) (build n x)
  record Index : Set where
    constructor index
    field
      key : ℕ
      first second third : ℕ → Tree
  make : {n : ℕ} → Index
  make {n} = index n (λ x → build 12 n) (λ x → build 12 n) (λ x → build 12 n)
  data Family (i : Index) : Set where
    wrap : Family i
  use : (i : Index) → Family i → ℕ
  use i x = Index.key i
  example : ∀ {n} → Family (make {n}) → ℕ
  example x = use make x

  selected : ∀ {n} (x : Family (make {n})) → example x ≡ n
  selected x = refl

-- Backoff decides whether to try a reflexivity proof. Skipping a probe
-- falls through to the complete comparison, even after a long run of
-- misses. An exact witness is the only way a probe can discharge a call.
module SpineAdmission {A : Set} (compare : A → A → Bool)
                      (reflexive : ∀ x → compare x x ≡ true) where
  choose : ∀ x y → ℕ → Maybe (x ≡ y) → Bool
  choose x y (suc _) _ = compare x y
  choose x y zero nothing = compare x y
  choose x .x zero (just refl) = true

  agrees : ∀ x y delay proof → choose x y delay proof ≡ compare x y
  agrees x y (suc n) proof = refl
  agrees x y zero nothing = refl
  agrees x .x zero (just refl) rewrite reflexive x = refl

-- A partial application first compares arguments without solving.
-- A branch can sequence checks or try a fallback after a mismatch.
-- Only a query can consult the mode or change the solution state.
module SpineReplay (State : Set) where
  data Walk : Set where
    done   : Bool → Walk
    query  : (Bool → State → Maybe State) → Walk
    branch : Walk → Walk → Walk → Walk

  answer : Bool → State → Maybe State
  answer true  s = just s
  answer false s = nothing

  run : Bool → Walk → State → Maybe State
  run m (done b) s = answer b s
  run m (query f) s = f m s
  run m (branch c yes no) s with run m c s
  ... | just t  = run m yes t
  ... | nothing = run m no s

  -- Nothing means that the ordinary comparison must decide the result.
  -- A query on an untaken branch does not affect the current walk.
  inspect : Walk → Maybe Bool
  inspect (done b) = just b
  inspect (query f) = nothing
  inspect (branch c yes no) with inspect c
  ... | nothing    = nothing
  ... | just true  = inspect yes
  ... | just false = inspect no

  independent : ∀ m w s b → inspect w ≡ just b → run m w s ≡ answer b s
  independent m (done true) s .true refl = refl
  independent m (done false) s .false refl = refl
  independent m (query f) s b ()
  independent m (branch c yes no) s b ok with inspect c in seen
  ... | nothing = impossible ok
    where
    impossible : ∀ {b : Bool} {A : Set} → nothing ≡ just b → A
    impossible ()
  ... | just true rewrite independent m c s true seen =
    independent m yes s b ok
  ... | just false rewrite independent m c s false seen =
    independent m no s b ok

  replay-unnecessary : ∀ w s → inspect w ≡ just true → run true w s ≡ just s
  replay-unnecessary w s = independent true w s true

  -- Charge one unit per visited node. After checking the condition,
  -- only the remaining allowance is available to the chosen branch.
  -- Both a query and an exhausted allowance leave the decision open.
  data Progress : Set where
    retry : Progress
    finished : Bool → ℕ → Progress

  bounded : ℕ → Walk → Progress
  bounded zero _ = retry
  bounded (suc n) (done b) = finished b n
  bounded (suc n) (query f) = retry
  bounded (suc n) (branch c yes no) with bounded n c
  ... | retry = retry
  ... | finished true k = bounded k yes
  ... | finished false k = bounded k no

  -- Extending a completed inspection leaves the entire increment unused.
  -- This holds for either answer and does not turn a mismatch into success.
  extend : ∀ n w b k extra → bounded n w ≡ finished b k →
           bounded (n + extra) w ≡ finished b (k + extra)
  extend zero w b k extra ()
  extend (suc n) (done b) .b .n extra refl = refl
  extend (suc n) (query f) b k extra ()
  extend (suc n) (branch c yes no) b k extra ok with bounded n c in seen
  ... | retry = impossible ok
    where
    impossible : ∀ {b k} {A : Set} → retry ≡ finished b k → A
    impossible ()
  ... | finished true r rewrite extend n c true r extra seen =
    extend r yes b k extra ok
  ... | finished false r rewrite extend n c false r extra seen =
    extend r no b k extra ok

  finished-inspection : ∀ n w b k →
    bounded n w ≡ finished b k → inspect w ≡ just b
  finished-inspection zero w b k ()
  finished-inspection (suc n) (done b) .b .n refl = refl
  finished-inspection (suc n) (query f) b k ()
  finished-inspection (suc n) (branch c yes no) b k ok with bounded n c in seen
  ... | retry = impossible ok
    where
    impossible : ∀ {b k} {A : Set} → retry ≡ finished b k → A
    impossible ()
  ... | finished true r rewrite finished-inspection n c true r seen =
    finished-inspection r yes b k ok
  ... | finished false r rewrite finished-inspection n c false r seen =
    finished-inspection r no b k ok

  -- Only success can replace ordinary comparison. A call may ignore
  -- an argument, so a negative answer still requires comparing results.
  bounded-success : ∀ n w s k →
    bounded n w ≡ finished true k → run true w s ≡ just s
  bounded-success n w s k ok =
    replay-unnecessary w s (finished-inspection n w true k ok)

  -- Assume the key identifies the same ordered walk at the same state.
  -- A completed read can replace a later occurrence during inspection.
  -- If a query has been observed, the original walk is still required
  -- at the solving boundary, including any assignments in the condition.
  data Seen (w : Walk) (s : State) : Bool → Set where
    quiet     : inspect w ≡ just true → Seen w s false
    requested : run false w s ≡ just s → Seen w s true

  read-success : ∀ w s {flag} → Seen w s flag → run false w s ≡ just s
  read-success w s (quiet ok)     = independent false w s true ok
  read-success w s (requested ok) = ok

  skip-read : ∀ w yes no s {flag} → Seen w s flag →
              run false (branch w yes no) s ≡ run false yes s
  skip-read w yes no s seen rewrite read-success w s seen = refl

  resume : Bool → Walk → Walk → State → Maybe State
  resume true  original _         s = run true original s
  resume false _        shortened s = run true shortened s

  preserve-replay : ∀ w yes no s {flag} → Seen w s flag →
                    resume flag (branch w yes no) yes s ≡ run true (branch w yes no) s
  preserve-replay w yes no s (quiet ok) rewrite replay-unnecessary w s ok = refl
  preserve-replay w yes no s (requested ok) = refl

  -- Every occupied slot carries a successful observation from this
  -- inspection. Protecting the first slot can evict different evidence
  -- but cannot create evidence for a new comparison.
  module Bucket (s : State) (flag : Bool) where
    record Entry : Set where
      constructor entry
      field
        walk : Walk
        valid : Seen walk s flag

    data Four : Set where
      slots : Entry → Entry → Entry → Entry → Four

    insert : Bool → Entry → Four → Four
    insert false new (slots a b c d) = slots new a b c
    insert true new (slots a b c d) = slots a new b c

    front : Four → Entry
    front (slots a b c d) = a

    successful : ∀ keep new old →
      let e = front (insert keep new old) in run false (Entry.walk e) s ≡ just s
    successful false (entry w ok) (slots a b c d) = read-success w s ok
    successful true new (slots (entry w ok) b c d) = read-success w s ok

-- Under the final solution store, comparing all four arguments
-- suffices for a path image that forwards them in order. The checker
-- separately establishes that the family closes over the carrier.
module ForwardedPath (Value Interval : Set)
                     (path : Value → (Interval → Value) → Value → Value → Value)
                     where
  image : Value → Value → Value → Value → Value
  image l a x y = path l (λ _ → a) x y

  congruent : ∀ {l m a b x y u v} →
              l ≡ m → a ≡ b → x ≡ u → y ≡ v →
              image l a x y ≡ image m b u v
  congruent refl refl refl refl = refl

-- Each element represents a pair of arguments at one solution state.
-- Spines store the last argument first. A read visits the prefix first,
-- while the bounded probe can notice a witness in the suffix.
module BlockedRead {Pair : Set} (read witness : Pair → Bool)
                   (sound : ∀ p → witness p ≡ true → read p ≡ false) where
  both : Bool → Bool → Bool
  both true  b = b
  both false _ = false

  spine : List Pair → Bool
  spine []       = true
  spine (p ∷ ps) = both (spine ps) (read p)

  probe : ℕ → List Pair → Bool
  probe zero    _        = false
  probe (suc _) []       = false
  probe (suc n) (p ∷ ps) with witness p
  ... | true  = true
  ... | false = probe n ps

  stop : ∀ b → both b false ≡ false
  stop true  = refl
  stop false = refl

  skip-read : ∀ n ps → probe n ps ≡ true → spine ps ≡ false
  skip-read zero    _        ()
  skip-read (suc _) []       ()
  skip-read (suc n) (p ∷ ps) hit with witness p in seen
  ... | true  rewrite sound p seen = stop (spine ps)
  ... | false rewrite skip-read n ps hit = refl

-- A retry includes its original context. State includes the solution
-- store and pending equations. This argument concerns semantic results,
-- with the runtime charging a separate step for each reuse.
module QuietRetries {Equation State : Set}
                    (retry : Equation → State → Maybe State) where
  run : List Equation → State → Maybe State
  run []       s = just s
  run (q ∷ qs) s with retry q s
  ... | nothing = nothing
  ... | just t  = run qs t

  data Quiet (s : State) : List Equation → Set where
    empty : Quiet s []
    step : ∀ {q qs} → retry q s ≡ just s → Quiet s qs → Quiet s (q ∷ qs)

  prepend : List Equation → List Equation → List Equation
  prepend []       rest = rest
  prepend (q ∷ qs) rest = q ∷ prepend qs rest

  skip-repeat : ∀ q s between rest →
                retry q s ≡ just s → Quiet s between →
                run (prepend between (q ∷ rest)) s ≡ run (prepend between rest) s
  skip-repeat q s [] rest ok empty rewrite ok = refl
  skip-repeat q s (p ∷ ps) rest ok (step same tail)
    rewrite same = skip-repeat q s ps rest ok tail

-- A path retry gets the ordered operands, level, origin and inversion
-- context in its input. Inspecting argument depth is a separate choice.
-- Only a result obtained without that choice can cross argument depths.
module PathRetries {Input State : Set} where
  data Decision : Set where
    returned : Maybe State → Decision
    consult : (ℕ → Maybe State) → Decision

  at-depth : Decision → ℕ → Maybe State
  at-depth (returned result) _ = result
  at-depth (consult next) d = next d

  data Request : Set where
    at : Input → ℕ → Request

  module Checked (check : Input → State → Decision) where
    retry : Request → State → Maybe State
    retry (at x d) s = at-depth (check x s) d

    module Pass = QuietRetries retry

    -- Equality of inputs and the absence of an observation are
    -- obligations of the implementation, including in failed branches.
    skip-copy : ∀ {x y} d s between rest →
                x ≡ y → check x s ≡ returned (just s) →
                Pass.Quiet s between →
                Pass.run (Pass.prepend between (at y d ∷ rest)) s ≡
                Pass.run (Pass.prepend between rest) s
    skip-copy {x} d s between rest refl ok quiet =
      Pass.skip-repeat (at x d) s between rest stable quiet
      where
      stable : retry (at x d) s ≡ just s
      stable rewrite ok = refl

-- Retained applications store the last argument first. A successful
-- inspection must establish equality at every position. Nothing here
-- infers equality of arguments from equality of the two results.
module RetainedCalls (Value : Set) (apply : Value → Value → Value) where
  data Agree : List Value → List Value → Set where
    empty : Agree [] []
    argument : ∀ {x y xs ys} → Agree xs ys → x ≡ y → Agree (x ∷ xs) (y ∷ ys)

  image : Value → List Value → Value
  image f []       = f
  image f (x ∷ xs) = apply (image f xs) x

  congruent : ∀ f {xs ys} → Agree xs ys → image f xs ≡ image f ys
  congruent f empty = refl
  congruent f (argument prefix refl) rewrite congruent f prefix = refl

-- A successful lambda inspection has a relative stack height. A later
-- caller translates that height to its own depth and reserves a margin
-- for capture probes. Reuse must also bound the translated height for
-- an enclosing read that will itself be reused.
module InspectionDepth where
  open import Agda.Builtin.Nat using (_+_)

  infix 4 _≤_
  data _≤_ : ℕ → ℕ → Set where
    base : ∀ {n} → zero ≤ n
    step : ∀ {m n} → m ≤ n → suc m ≤ suc n

  trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  trans base q = base
  trans (step p) (step q) = step (trans p q)

  translate : ∀ d {x y} → x ≤ y → d + x ≤ d + y
  translate zero p = p
  translate (suc d) p = step (translate d p)

  reserve : ∀ peak pad → peak ≤ peak + pad
  reserve zero pad = base
  reserve (suc n) pad = step (reserve n pad)

  fits : ∀ depth margin {used bound limit} → used ≤ bound
       → (depth + bound) + margin ≤ limit → depth + used ≤ limit
  fits d m {bound = b} p room =
    trans (translate d p) (trans (reserve (d + b) m) room)

  enclosing : ∀ d {used bound outer} → used ≤ bound
            → d + bound ≤ outer → d + used ≤ outer
  enclosing d p joined = trans (translate d p) joined
