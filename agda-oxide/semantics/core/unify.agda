{-# OPTIONS --safe --without-K #-}

module unify where

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_; _==_; mod-helper) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Primitive using (Level; _⊔_)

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

-- During an interval of stable solutions the same open readback can be
-- evaluated at every face. Each map still supplies its own endpoints.
-- The runtime must establish stability again after a successful solve.
module FaceReadback {Term Map Result : Set} (at : Map → Term → Result) where
  fresh : List (Σ Map (λ _ → Term)) → List Result
  fresh [] = []
  fresh ((m , t) ∷ rest) = at m t ∷ fresh rest

  shared : Term → List (Σ Map (λ _ → Term)) → List Result
  shared t [] = []
  shared t ((m , _) ∷ rest) = at m t ∷ shared t rest

  data Stable (t : Term) : List (Σ Map (λ _ → Term)) → Set where
    done : Stable t []
    step : ∀ {m u rest} → t ≡ u → Stable t rest → Stable t ((m , u) ∷ rest)

  preserves : ∀ {t xs} → Stable t xs → shared t xs ≡ fresh xs
  preserves done = refl
  preserves (step refl rest) rewrite preserves rest = refl

-- After selecting one field of a complementary system, two proof slots
-- precede the endpoint. The body can use any function of its indicated
-- reads. Only the tail positions actually read must survive restriction.
module FaceSlots {Value : Set} (restrict : Value → Value) where
  all-slots : List Value → List Value
  all-slots [] = []
  all-slots (x ∷ xs) = restrict x ∷ all-slots xs

  lookup : List Value → ℕ → Maybe Value
  lookup [] _ = nothing
  lookup (x ∷ xs) zero = just x
  lookup (x ∷ xs) (suc i) = lookup xs i

  data Independent : List Value → ℕ → Set where
    here : ∀ {x xs} → restrict x ≡ x → Independent (x ∷ xs) zero
    later : ∀ {x xs i} → Independent xs i → Independent (x ∷ xs) (suc i)

  keep : ∀ {xs i} → Independent xs i → lookup (all-slots xs) i ≡ lookup xs i
  keep (here eq) rewrite eq = refl
  keep (later ok) = keep ok

  data Covered (xs : List Value) : ℕ → Set where
    branch : Covered xs zero
    outer : Covered xs (suc zero)
    point : Covered xs (suc (suc zero))
    tail : ∀ {i} → Independent xs i → Covered xs (suc (suc (suc i)))

  data Reads (xs : List Value) : List ℕ → Set where
    done : Reads xs []
    read : ∀ {i is} → Covered xs i → Reads xs is → Reads xs (i ∷ is)

  gather : List Value → List ℕ → List (Maybe Value)
  gather env [] = []
  gather env (i ∷ is) = lookup env i ∷ gather env is

  same : ∀ proof endpoint {xs is} → Reads xs is →
         gather (proof ∷ proof ∷ endpoint ∷ all-slots xs) is ≡
         gather (proof ∷ proof ∷ endpoint ∷ xs) is
  same p e done = refl
  same p e (read branch rest) rewrite same p e rest = refl
  same p e (read outer rest) rewrite same p e rest = refl
  same p e (read point rest) rewrite same p e rest = refl
  same p e (read (tail ok) rest) rewrite keep ok | same p e rest = refl

  selected : ∀ (body : List (Maybe Value) → Value) proof endpoint {xs is} → Reads xs is →
             body (gather (proof ∷ proof ∷ endpoint ∷ all-slots xs) is) ≡
             body (gather (proof ∷ proof ∷ endpoint ∷ xs) is)
  selected body p e ok rewrite same p e ok = refl

-- The middle family of composition is independent of its proof input.
-- Both irrelevant goals still obtain witnesses after that input drops.
module NarrowedEvidence where
  f : ℕ → .Bool → ℕ
  f zero _ = zero
  f (suc n) p = suc (f n p)

  back : ∀ n .(p : Bool) → f n p ≡ n
  back zero _ = refl
  back (suc n) p rewrite back n p = refl

  compose : {A : Set} {B : A → Set} {C : {x : A} → B x → Set} →
            (∀ {x} (y : B x) → C y) → (g : (x : A) → B x) → (x : A) → C (g x)
  compose f g x = f (g x)

  injective : .(p q : Bool) → (n m : ℕ) → f n p ≡ f m q → n ≡ m
  injective p q n m rewrite back n p | back m q = λ eq → eq

  identity : (i j : ℕ) → i ≡ j → i ≡ j
  identity i j eq = eq

  test : (n m : ℕ) → f n true ≡ f m false → n ≡ m
  test n m = compose (injective _ _ n m) (identity _ _)

  computes : test 0 0 refl ≡ refl
  computes = refl

-- The first argument constrains only a field of an unknown record.
-- Its second argument supplies the record needed to recheck that field.
module ProjectedHole where
  record Box : Set₁ where
    constructor box
    field carrier : Set

  data At (A : Set) : Set where
    at : At A

  data Tag (b : Box) : Set where
    tag : Tag b

  use : {b : Box} → At (Box.carrier b) → Tag b → ℕ
  use _ _ = zero

  check : (A : Set) → At (A → A) → Tag (box (A → A)) → ℕ
  check A x t = use x t

  computes : check ℕ at tag ≡ zero
  computes = refl

-- The law supplies the two projections of r. The inferred operation
-- must also compute when given the fields as separate arguments.
module WrappedPair where
  record Pair : Set where
    constructor pair
    field
      fst snd : ℕ
  open Pair using (fst; snd)

  -- Rebuilding an eta pair before observing a line preserves its value
  -- at every coordinate, including the two endpoints.
  replay : ∀ {I A : Set} (line : Pair → I → A) (x : Pair) (i : I) →
           line (pair (fst x) (snd x)) i ≡ line x i
  replay line x i = refl

  -- When both projected equations compare the same two pairs, eta
  -- determines the original value without a choice of new fields.
  projections : (p q : Pair) → fst p ≡ fst q → snd p ≡ snd q → p ≡ q
  projections (pair a b) (pair .a .b) refl refl = refl

  data Wrapped : Set where
    wrap : Pair → Wrapped

  pick : (F : ℕ → ℕ → Wrapped) → ((r : Pair) → F (fst r) (snd r) ≡ wrap r) → Wrapped
  pick F law = F 0 1

  result : Wrapped
  result = pick _ (λ r → refl)

  computes : result ≡ wrap (pair 0 1)
  computes = refl

  swapped : Wrapped
  swapped = flip _ (λ r → refl)
    where
      flip : (F : ℕ → ℕ → Wrapped) → ((r : Pair) → F (snd r) (fst r) ≡ wrap r) → Wrapped
      flip F law = F 0 1

  swapped-computes : swapped ≡ wrap (pair 1 0)
  swapped-computes = refl

  -- A rigid function can also observe the whole record. The inferred
  -- family must supply both fields in declaration order.
  apply : (g : Pair → ℕ) (F : ℕ → ℕ → ℕ) →
          ((r : Pair) → F (fst r) (snd r) ≡ g r) → ℕ
  apply g F law = F 2 3

  inferred : (g : Pair → ℕ) → ℕ
  inferred g = apply g _ (λ r → refl)

  inferred-computes : (g : Pair → ℕ) → inferred g ≡ g (pair 2 3)
  inferred-computes g = refl

  -- The trailing argument and the binder introduced by the function
  -- type remain independent of the two fields in the inverse.
  rebuild-family : (Pair → ℕ → ℕ → Set) → ℕ → ℕ → ℕ → Set
  rebuild-family Q x y k = (n : ℕ) → Q (pair x y) k n

  under-binder : (Q : Pair → ℕ → ℕ → Set) (r : Pair) (k : ℕ) →
                 rebuild-family Q (fst r) (snd r) k ≡ ((n : ℕ) → Q r k n)
  under-binder Q r k = refl

  -- Recover the pair itself, including through a projected call
  -- whose definition is still pending at the use site.
  rebuild : (F : ℕ → ℕ → Pair) → ((r : Pair) → F (fst r) (snd r) ≡ r) → Pair
  rebuild F law = F 3 5

  rebuilt : rebuild _ (λ r → refl) ≡ pair 3 5
  rebuilt = refl

  -- The two projections may arrive together under a different record.
  -- A left inverse inferred on these images computes at arbitrary inputs.
  Packed = Σ ℕ (λ _ → ℕ)

  recover : (to : Pair → Packed) (back : Packed → Pair) →
            ((r : Pair) → back (to r) ≡ r) → Packed → Pair
  recover to back law = back

  unpacked : (a b : ℕ) →
    recover (λ r → fst r , snd r) _ (λ r → refl) (a , b) ≡ pair a b
  unpacked a b = refl

  reversed : (a b : ℕ) →
    recover (λ r → snd r , fst r) _ (λ r → refl) (a , b) ≡ pair b a
  reversed a b = refl

  mutual
    observe : Pair → Pair

    through : (F : ℕ → ℕ → ℕ) →
              ((r : Pair) → F (snd r) (fst r) ≡ fst (observe r)) → ℕ
    through F law = F 3 5

    chosen : ℕ
    chosen = through _ (λ r → refl)

    observe r = r

  ordered : chosen ≡ 5
  ordered = refl

-- The list expected by test is outside i's scope. Once the inferred
-- mapping function is independent of i, the result fixes it to suc.
module NeutralMap where
  map : (ℕ → ℕ) → List ℕ → List ℕ
  map f [] = []
  map f (x ∷ xs) = f x ∷ map f xs

  h : List ℕ → List ℕ
  h [] = []
  h (x ∷ xs) = h xs

  module _ (P : List ℕ → Set)
           (test : {ys : List ℕ} → ((i : ℕ) → P ys) → P (h ys))
           (mapped : {f : ℕ → ℕ} → (xs : List ℕ) → P (map f xs)) where

    inferred : (xs : List ℕ) → P (h (map suc xs))
    inferred xs = test (λ i → mapped xs)

    result : (xs : List ℕ) → inferred xs ≡ test (λ i → mapped {suc} xs)
    result xs = refl

-- The hidden argument of cong is first checked under x, y, z and p.
-- The inferred operation only gets its two operands. Associativity
-- then fixes the hidden argument to z.
module RigidOperation (f op : ℕ → ℕ → ℕ)
                      (cong : ∀ x y {z} → x ≡ y → f x z ≡ f y z)
                      (assoc : ∀ x y z → f (op x y) z ≡ f x (f y z))
                      (use : {g : ℕ → ℕ → ℕ} → (∀ x y z → x ≡ y → g x z ≡ g y z) →
                             (∀ x y z → g (op x y) z ≡ g x (g y z)) → ℕ) where
  inferred : ℕ
  inferred = use (λ x y z p → cong x y p) assoc

  computed : inferred ≡ use {f} (λ x y z p → cong x y {z} p) assoc
  computed = refl

-- The first proof makes the second argument immaterial. Only then can
-- the diagonal equation determine the operation.
module _ (choose : {f : ℕ → ℕ → ℕ} → (∀ x y z → f x y ≡ f x z) →
                   (∀ x → f x x ≡ x) → ℕ) where
  inferred-choice : ℕ
  inferred-choice = choose (λ x y z → refl) (λ x → refl)

  agrees : inferred-choice ≡ choose {λ x _ → x} (λ x y z → refl) (λ x → refl)
  agrees = refl

-- The product supplied under i must be independent of i. The final
-- equation for the sum determines both the prefix and the hidden factor.
module ProductScope (P : ℕ → Set)
                    (take : ∀ {a b} → ((i : ℕ) → P b) → P (a + b))
                    (give : ∀ m {k} → P (m * suc k)) where
  inferred : ∀ m k → P (suc (k + m * suc k))
  inferred m k = take (λ i → give m)

  product-agrees : ∀ m k → inferred m k ≡ take {suc k} (λ i → give m {k})
  product-agrees m k = refl

module SingletonCall where
  choose : Bool → ⊤ → ⊤
  choose true x = x
  choose false x = x

  agrees-with-call : ∀ b x → choose b x ≡ x
  agrees-with-call b x = refl

-- The preceding result is still waiting for the recursive clauses.
-- Its first projection nevertheless fixes the left operand of plus.
module PendingSummand where
  open Σ using (fst)

  step : ∀ m n → m + suc n ≡ suc (m + n)
  step zero n = refl
  step (suc m) n rewrite step m n = refl

  build : (n : ℕ) → Σ ℕ (λ k → k + suc n ≡ suc (k + n))
  build zero = zero , refl
  build (suc n) = build n .fst , step _ _

-- The family has one more binder than its universe. The endpoint
-- equations then determine the hidden relation level.
module RelationLevels where
  open import Agda.Primitive using (lsuc)

  data End : Set where
    lo hi : End

  module _ {a b : Level} (A : End → Set a)
           (R : (i : End) → A i → A i → Set b)
           (P : {c : Level} (B : End → Set c) → B lo → B hi → Set c) where
    inferred : Set (a ⊔ lsuc b)
    inferred = P (λ i → A i → A i → Set _) (R lo) (R hi)

    computes : inferred ≡ P (λ i → A i → A i → Set b) (R lo) (R hi)
    computes = refl

-- The motive of elim must have one fixed universe, lsuc (a ⊔ b).
-- At the constructor, the two bounds then force b to be a.
module MotiveLevels where
  open import Agda.Primitive using (lsuc)
  private variable a : Level

  data Box : Set where
    box : Bool → Box

  elim : ∀ {c} {P : Box → Set c} → ((x : Bool) → P (box x)) → (t : Box) → P t
  elim k (box x) = k x

  data Wrap (a b : Level) (t : Box) : Set (lsuc (a ⊔ b)) where
    wrap : (a ⊔ b) ≡ a → (a ⊔ b) ≡ b → Wrap a b t

  infer : (t : Box) → Wrap a _ t
  infer = elim (λ x → wrap refl refl)

  computes : ∀ {a} (x : Bool) → infer {a} (box x) ≡ wrap {a} {a} {box x} refl refl
  computes x = refl

-- Generalization places a before the written X in the telescope.
-- The implicit level in the result was created in the opposite order.
module PermutedLevels where
  private variable a : Level

  data Bounds (a b : Level) : Set where
    both : (a ⊔ b) ≡ a → (b ⊔ a) ≡ b → Bounds a b

  infer : (X : Set a) → Bounds a _
  infer X = both refl refl

  computes : ∀ {a} (X : Set a) → infer X ≡ both refl refl
  computes X = refl

-- The inferred level depends on two generalized parameters and two
-- written binders. Both witnesses force the level of A.
module GeneralizedLevels where
  private
    variable
      ℓ : Level
      A : Set ℓ

  data Meets {a b : Level} (p : a ⊔ b ≡ a) (q : b ⊔ a ≡ b) : Set where
    ok : Meets p q

  infer : (x y : A) → Meets {ℓ} refl refl
  infer x y = ok

  computes : ∀ {a} {B : Set a} (x y : B) → infer x y ≡ ok {a} {a} {refl} {refl}
  computes x y = refl

module ReciprocalLevels where
  open import Agda.Primitive using (lsuc)

  same-result : ∀ {a b result : Level} → a ≡ result → b ≡ result → a ≡ b
  same-result refl refl = refl

  antisymmetry : ∀ {a b : Level} → a ≡ (a ⊔ b) → b ≡ (a ⊔ b) → a ≡ b
  antisymmetry left right = same-result left right

  -- Only the two bounds determine the second level under the binder.
  select : ∀ {a b : Level} → (a ⊔ b) ≡ a → (b ⊔ a) ≡ b → Level
  select {b = b} _ _ = b

  inferred : Level → Level
  inferred a = select {a} refl refl

  computes : ∀ a → inferred a ≡ a
  computes a = refl

  -- A successor is part of the common bound even when its two
  -- occurrences lie under different numbers of binders.
  select-under : ∀ {a b : Level} → (a ⊔ b) ≡ a
               → ((x : Level) → (b ⊔ a) ≡ b) → Level
  select-under {b = b} _ _ = b

  inferred-suc : Level → Level
  inferred-suc a = select-under {lsuc a} refl (λ _ → refl)

  computes-suc : ∀ a → inferred-suc a ≡ lsuc a
  computes-suc a = refl

  -- The two unknown levels depend on c. Opposite bounds identify
  -- them before the maximum fixes their common value.
  choose : ∀ {a b : Level} (c : Level)
         → (a ⊔ b) ≡ a → (b ⊔ a) ≡ b → (a ⊔ b) ≡ c → Level
  choose {b = b} _ _ _ _ = b

  shared : Level → Level
  shared c = choose c refl refl refl

  shared-computes : ∀ c → shared c ≡ c
  shared-computes c = refl

  apply : ∀ {a} {A B : Set a} → List (A → B) → List A → List B
  apply fs xs = []

  data At {a} {A : Set a} : List A → Set a where
    at : ∀ xs → At xs

  private
    variable
      a : Level
      A B : Set a

  shared-level : ∀ {fs : List (A → B)} {xs : List A} → At (apply fs xs)
  shared-level = at []

add-left add-right : ℕ → ℕ → ℕ
add-left k n = k + n
add-right k n = k + n

iterate : (ℕ → ℕ) → ℕ → ℕ
iterate f zero = zero
iterate f (suc n) = f (iterate f n)

-- The calls to iterate remain blocked on n. Their function arguments agree
-- when the checked argument telescopes are applied to a fresh variable.
partial-functions-agree : ∀ k n → iterate (add-left k) n ≡ iterate (add-right k) n
partial-functions-agree k n = refl

module ProductPredicates where
  Pair : Set
  Pair = Σ Bool (λ _ → Bool)

  Product : ∀ {a b} → (Bool → Set a) → (Bool → Set b) → Pair → Set (a ⊔ b)
  Product P Q (x , y) = Σ (P x) (λ _ → Q y)

  Pointwise : ∀ {a b} → (Bool → Bool → Set a) → (Bool → Bool → Set b) →
              Pair → Pair → Set (a ⊔ b)
  Pointwise R S (x , y) (u , v) = Σ (R x u) (λ _ → S y v)

  data Box {a} (P : Pair → Set a) : Set a where
    box : Box P

  value : ∀ {a b} {P : Bool → Set a} {Q : Bool → Set b} → Box (Product P Q)
  value = box

  inferred : ∀ {a b} (R : Bool → Bool → Set a) (S : Bool → Bool → Set b) (xy : Pair) →
             Box (Pointwise R S xy)
  inferred R S xy = value

module DatatypeAlias where
  data Index : ℕ → Set where
    index : ∀ {n} → Index n

  data Tagged : (n : ℕ) → Index n → Set where
    tagged : ∀ {n i} → Tagged n i

  Alias : (n : ℕ) → Index n → Set
  Alias n i = Tagged n i

  data Box (P : (n : ℕ) → Index n → Set) : Set where
    box : Box P

  alias-eta : Tagged ≡ Alias
  alias-eta = refl

  use-alias : Box Tagged → Box Alias
  use-alias tagged-box = tagged-box

  module Universe {a : Level} (A : Set a) where
    data Family {b} (P : A → Set b) : List A → Set (a ⊔ b) where
      family : ∀ xs → Family P xs

    data With {b} (Q : List A → Set b) : Set b where
      with-family : With Q

    value : ∀ {b} {P} → With (Family {b} P)
    value = with-family

    At : List A → Set a
    At xs = Family (λ _ → A) xs

    inferred : With At
    inferred = value

length : List ℕ → ℕ
length [] = zero
length (_ ∷ xs) = suc (length xs)

offset : ∀ m {n} → suc (n + m) ≡ suc (n + m) → ℕ
offset m {n} _ = n

-- Addition may return a list length that is itself blocked. A different
-- rigid head lets conversion recover the first addend from two sums.
get-offset : List ℕ → List ℕ → ℕ
get-offset xs zs = offset (length xs) (refl {x = length (zero ∷ zs) + length xs})

blocked-addends : get-offset (1 ∷ []) (2 ∷ 3 ∷ []) ≡ 2
blocked-addends = refl

module FixedListSuffix where
  append : List ℕ → List ℕ → List ℕ
  append [] ys = ys
  append (x ∷ xs) ys = x ∷ append xs ys

  copy : List ℕ → List ℕ
  copy [] = []
  copy (x ∷ xs) = x ∷ copy xs

  data At (xs : List ℕ) : Set where
    at : At xs

  atAppend : (xs ys : List ℕ) → At (append xs ys)
  atAppend xs ys = at

  inferPrefix : (xs ys : List ℕ) → At (append (copy xs) (copy ys))
  inferPrefix xs ys = atAppend _ (copy ys)

  inferredPrefix : ∀ xs ys → inferPrefix xs ys ≡ atAppend (copy xs) (copy ys)
  inferredPrefix xs ys = refl

  -- A free suffix could be the entire result of the rigid application.
  alternativeSpine : ∀ xs ys → append [] (append (copy xs) (copy ys)) ≡
                      append (copy xs) (copy ys)
  alternativeSpine xs ys = refl

module Remainder where
  data Empty : Set where

  Positive : ℕ → Set
  Positive zero = Empty
  Positive (suc _) = ⊤

  record Divisor (n : ℕ) : Set where
    field positive : Positive n

  remainder : (n d : ℕ) → .{{_ : Divisor d}} → ℕ
  remainder n (suc d) = mod-helper 0 d n d

  congruence : ∀ {n m d} → .{{_ : Divisor d}} → n ≡ m → remainder n d ≡ remainder m d
  congruence refl = refl

  -- Comparing the blocked remainders determines the implicit divisor.
  inferred-divisor : ∀ {n m} d → .{{_ : Divisor d}} → n ≡ m → remainder n d ≡ remainder m d
  inferred-divisor d equality = congruence equality

-- Two different variables of a fieldless eta record have the same
-- record expansion. The domain, including its parameters, matters.
unit-eta : (x y : ⊤) → x ≡ y
unit-eta _ _ = refl

-- Two applications of one head compare their arguments at the head's
-- domains, so arguments of a fieldless eta record do not distinguish them.
same-head-unit-arguments : (g : ⊤ → Bool) (x y : ⊤) → g x ≡ g y
same-head-unit-arguments _ _ _ = refl

record WrappedUnit : Set where
  field
    content : ⊤

wrapped-unit-eta : (x y : WrappedUnit) → x ≡ y
wrapped-unit-eta _ _ = refl

record Tag (A : Set) : Set where

parameterized-unit-eta : ∀ {A} (x y : Tag A) → x ≡ y
parameterized-unit-eta _ _ = refl

-- The domain of the constructor field identifies a dependent function
-- whose result record has no relevant observations at any input.
record Hidden (A : Set) : Set where
  field
    .carrier : A

Carrier : ℕ → Set
Carrier zero = ℕ
Carrier (suc n) = Bool

data Outcome : Set where
  answer : ((n : ℕ) → Hidden (Carrier n)) → Outcome

answers-agree : (f g : (n : ℕ) → Hidden (Carrier n)) → answer f ≡ answer g
answers-agree f g = refl

-- The payloads are abstract. Each write records the previous cell, and
-- undo visits the writes newest first, including repeated writes.
read : ℕ → List ℕ → ℕ
read i [] = 0
read zero (x ∷ xs) = x
read (suc i) (x ∷ xs) = read i xs

write : ℕ → ℕ → List ℕ → List ℕ
write i value [] = []
write zero value (x ∷ xs) = value ∷ xs
write (suc i) value (x ∷ xs) = x ∷ write i value xs

undo-write : ∀ i value cells →
  write i (read i cells) (write i value cells) ≡ cells
undo-write i value [] = refl
undo-write zero value (x ∷ xs) = refl
undo-write (suc i) value (x ∷ xs) rewrite undo-write i value xs = refl

data Edit : Set where
  set-at : ℕ → ℕ → Edit

apply-edits : List Edit → List ℕ → List ℕ
apply-edits [] cells = cells
apply-edits (set-at i value ∷ edits) cells =
  apply-edits edits (write i value cells)

undo-edits : List Edit → List ℕ → List ℕ → List ℕ
undo-edits [] original final = final
undo-edits (set-at i value ∷ edits) original final =
  write i (read i original) (undo-edits edits (write i value original) final)

rollback-restores-cells : ∀ edits cells →
  undo-edits edits cells (apply-edits edits cells) ≡ cells
rollback-restores-cells [] cells = refl
rollback-restores-cells (set-at i value ∷ edits) cells
  rewrite rollback-restores-cells edits (write i value cells) =
  undo-write i value cells

-- A metavariable applied to distinct variables, ?m x₀ … xₙ = t, is solved by
-- renaming t: each variable of the spine becomes the parameter at its
-- position. Finding the positions is specified in `rename.agda`.

-- A variable that is given twice, ?m x x = t. A solution that does not
-- mention x is right whichever position is meant,
ignores : ∀ {A B : Set} (t : B) (x : A) → (λ (a b : A) → t) x x ≡ t
ignores t x = refl

-- but one that mentions it is not determined: both functions below satisfy
-- ?m x x = x, and they are different functions.
first second : ℕ → ℕ → ℕ
first a b = a
second a b = b

first-solves : ∀ x → first x x ≡ x
first-solves x = refl

second-solves : ∀ x → second x x ≡ x
second-solves x = refl

differ : first 0 1 ≡ second 0 1 → 0 ≡ 1
differ p = p

-- So such an equation is solved only when t does not mention x, and is
-- postponed otherwise.

-- Postponed, it still says something: ?g f x y x = f x has no use for y.
-- With y dropped, a second equation ?g f x y y = f y is a pattern, and its
-- solution satisfies both.
solution : {A B : Set} → (A → B) → A → A → A → B
solution f x y z = f z

solves₁ : ∀ {A B : Set} (f : A → B) x y → solution f x y x ≡ f x
solves₁ f x y = refl

solves₂ : ∀ {A B : Set} (f : A → B) x y → solution f x y y ≡ f y
solves₂ f x y = refl

-- The first equation alone would not do: this function satisfies it too,
-- and fails the second.
other : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
other f x y z = f x

other-solves₁ : ∀ f x y → other f x y x ≡ f x
other-solves₁ f x y = refl

other-fails₂ : other suc 0 1 1 ≡ suc 1 → 1 ≡ 2
other-fails₂ p = p

-- The second equation ?g from y (to x) = from (to x) lets us remove the
-- middle slot. With it gone, ?g from y y = from y determines the inverse
-- function. The application to x has a rigid head just as y does.
expose-inverse : (to : ℕ → ℕ) {from : ℕ → ℕ} →
                 ((x : ℕ) → from (to x) ≡ x) →
                 (y : ℕ) → from y ≡ from y
expose-inverse to inverse y = refl

infer-inverse : (to from : ℕ → ℕ) →
                ((x : ℕ) → from (to x) ≡ x) →
                (y : ℕ) → from y ≡ from y
infer-inverse to from inverse y = expose-inverse to inverse y

-- A matchable argument changes the reasoning: mask x zero mentions no x
-- after reduction, but its other branch still needs x.
mask : ℕ → ℕ → ℕ
mask x zero = zero
mask x (suc n) = x

mask-at-zero : ∀ x → mask x zero ≡ zero
mask-at-zero x = refl

mask-at-successor : ∀ x n → mask x (suc n) ≡ x
mask-at-successor x n = refl

-- Claim inserts an unknown A under the evidence binder. That unknown
-- cannot depend on evidence, since it occurs in the type of evidence.
-- Its scope is restricted first. The clause then determines A from n.
data Witness (A : Set) : Set where
  witness : A → Witness A

Claim : {A : Set} → Witness A → Set
Claim evidence = ℕ

read-witness : ∀ evidence (claim : Claim evidence) → ℕ
read-witness (witness n) claim = n

read-witness-β : read-witness (witness zero) zero ≡ zero
read-witness-β = refl

-- A function applied to a metavariable against the same function stuck on
-- a variable, f ?m = f x. If every clause of f gives a constructor, f ?m
-- can never reduce to the stuck f x, so the two are equal only as the same
-- application: ?m is x. For the function below that is the only solution,
decide : Bool → ℕ
decide true = 1
decide false = 0

decide-injective : ∀ b c → decide b ≡ decide c → b ≡ c
decide-injective true true p = refl
decide-injective false false p = refl

-- but a function that may reduce to itself has others: skip (suc x) is
-- skip x, so ?m = suc x solves skip ?m = skip x as well as ?m = x does.
skip : ℕ → ℕ
skip zero = zero
skip (suc n) = skip n

skip-two-solutions : ∀ x → skip (suc x) ≡ skip x
skip-two-solutions x = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl proof = proof

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

module AppliedFields where
  record Ops : Set where
    field
      left right : ℕ → ℕ

  open Ops using (left; right)

  -- The missing summand uses right, independently of left. Expanding
  -- the record by eta lets the first endpoint determine the hole.
  sibling : (r : Ops) (x : ℕ) → left r x ≡ right r x →
            left r x + right r x ≡ right r x + right r x
  sibling r x eq = cong (λ o → o + _) eq

  record Inputs : Set where
    field slot₁ slot₂ : ℕ
  open Inputs using (slot₁; slot₂)

  -- The extra argument is slot₂ r. The inferred summand needs slot₁ r.
  under-function : (r : Inputs) (F : ℕ → ℕ) → slot₂ r ≡ slot₂ r →
                   slot₂ r + F (slot₁ r) ≡ slot₂ r + F (slot₁ r)
  under-function r F eq = cong (λ x → x + _) eq

  record Nested : Set where
    field
      outer : ℕ
      inner : Inputs
  open Nested using (outer; inner)

  -- Both second fields are arguments of the unknown motive. Its
  -- first-field endpoints must still refer to the whole records.
  module SiblingInputs (R : ℕ → ℕ → Set) (choose : (n m : ℕ) → R n m) where
    apply : {P : ℕ → ℕ → Set} → ((x y : ℕ) → P x y) → (x y : ℕ) → P x y
    apply f x y = f x y

    infer : (x y : Inputs) → R (slot₁ x) (slot₁ y)
    infer x y = apply (λ _ _ → choose _ _) (slot₂ x) (slot₂ y)

    infer-β : (x y : Inputs) → infer x y ≡ choose (slot₁ x) (slot₁ y)
    infer-β x y = refl

    -- The first index needs both records. The second needs only the
    -- sibling of the last projected argument.
    nested : (x y : Nested) → R (outer x + outer y) (suc (slot₁ (inner y)))
    nested x y = apply (λ _ _ → choose _ _) (slot₂ (inner x)) (slot₂ (inner y))

    nested-β : (x y : Nested) →
      nested x y ≡ choose (outer x + outer y) (suc (slot₁ (inner y)))
    nested-β x y = refl

  -- Entering the codomain shifts the index of x. Both sibling
  -- projections must still refer to x after narrowing the motive.
  module FunctionIndex (F : ℕ → Set) (R : Set → Set) (choose : (A : Set) → R A) where
    apply : {P : ℕ → Set} → ((i : ℕ) → P i) → (i : ℕ) → P i
    apply f i = f i

    infer : (x : Nested) → R (F (outer x) → F (slot₁ (inner x)))
    infer x = apply (λ _ → choose _) (slot₂ (inner x))

    infer-β : (x : Nested) → infer x ≡ choose (F (outer x) → F (slot₁ (inner x)))
    infer-β x = refl

-- The result of the only reducing clause of trans is its second argument.
-- With q and r rigid, neither result can be headed by trans. The expected
-- equality determines the missing proof even though trans is stuck on it.
cong-trans : ∀ {A : Set} {x y : A} (p : x ≡ x) (q r : x ≡ y) →
             q ≡ r → trans p q ≡ trans p r
cong-trans p q r equality = cong (trans _) equality

-- Addition returns its second argument at zero and a constructor at suc.
-- The returned variable cannot itself be a stuck application of addition.
left-addend : ∀ {m} n → m + n ≡ m + n → ℕ
left-addend {m} n _ = m

infer-left-addend : ∀ m n → m + n ≡ m + n → ℕ
infer-left-addend m n equality = left-addend n equality

infer-left-addend-β : infer-left-addend 3 5 refl ≡ 3
infer-left-addend-β = refl

-- A successor result determines a successor addend when the right addend
-- is neutral. The remaining sum keeps the same right addend.
infer-successor-addend : ∀ m n → suc (m + n) ≡ suc (m + n) → ℕ
infer-successor-addend m n equality = left-addend n equality

infer-successor-addend-β : infer-successor-addend 3 5 refl ≡ 4
infer-successor-addend-β = refl

infer-literal-addend : ∀ n → suc (suc n) ≡ suc (suc n) → ℕ
infer-literal-addend n equality = left-addend n equality

infer-literal-addend-β : infer-literal-addend 5 refl ≡ 2
infer-literal-addend-β = refl

module GeneralizedMotive where
  data Choice (A B : Set) : Set where
    left : A → Choice A B
    right : B → Choice A B

  choose : ∀ {A B : Set} {P : Choice A B → Set} →
           ((a : A) → P (left a)) → ((b : B) → P (right b)) →
           (x : Choice A B) → P x
  choose f g (left a) = f a
  choose f g (right b) = g b

  combine : ∀ {A B C D : Set} → (A → C) → (B → D) → Choice A B → Choice C D
  combine f g (left a) = left (f a)
  combine f g (right b) = right (g b)

  infixr 8 _◆_
  _◆_ : ∀ {A : Set} {B : A → Set} {P : {a : A} → B a → Set} →
        ({a : A} (b : B a) → P b) → (f : (a : A) → B a) → (a : A) → P (f a)
  (f ◆ g) a = f (g a)

  infix 4 _≗_
  _≗_ : ∀ {A B : Set} → (A → B) → (A → B) → Set
  f ≗ g = ∀ x → f x ≡ g x

  private
    variable
      A B C D E : Set

  -- Both branches return the same generalized result type E.
  compose-choice : {f : A → B} {g : C → D} {h : B → E} {k : D → E} →
                   choose h k ◆ combine f g ≗ choose (h ◆ f) (k ◆ g)
  compose-choice (left a) = refl
  compose-choice (right c) = refl

-- A second returned argument can determine the missing proof. The nested
-- trans on the left has the same head, so that equation alone cannot
-- identify the proof. The equation at refl can do so.
cong-trans-refl : ∀ {A : Set} {x : A} (p q r : x ≡ x) →
                  trans q r ≡ refl → trans p (trans q r) ≡ trans p refl
cong-trans-refl p q r equality = cong (trans _) equality

-- The argument of the unknown function is stuck on a rigid proof. Both
-- endpoints mention p and q, but the known result mentions neither. The
-- remaining equation is a pattern and determines a constant function.
cong-constant : ∀ {A : Set} {x : A} (p q r : x ≡ x) →
                trans p q ≡ trans q p → r ≡ r
cong-constant p q r equality = cong _ equality

-- Only a call to clauses is finally stuck. Upstream binds _+_ as a
-- primitive and treats its stuck calls as matchable, so the motive
-- λ x → Q x _ over n + d stays unsolved and the declaration is rejected
-- (.x/fixtures/owned/rejected/metas/stuck_sum_motive.agda). The same
-- motive over a clause-defined addition prunes its argument and solves
-- the unknown.
module StuckArguments where
  plus : ℕ → ℕ → ℕ
  plus zero m = m
  plus (suc n) m = suc (plus n m)

  subst : (P : ℕ → Set) {x y : ℕ} → x ≡ y → P x → P y
  subst P refl p = p

  prune-stuck-call : (n d t : ℕ) → plus n d ≡ plus d n →
                     (Q : ℕ → ℕ → Set) → Q (plus n d) t → Q (plus d n) t
  prune-stuck-call n d t e Q q = subst (λ x → Q x _) e q

  -- An eta record constructor of variables is inverted through its
  -- projections. A data constructor can be matched on instead, so
  -- .x/fixtures/owned/rejected/metas/successor_family.agda leaves its
  -- family open.
  uncurry : {C : Σ ℕ (λ _ → ℕ) → Set} →
            ((x y : ℕ) → C (x , y)) → (p : Σ ℕ (λ _ → ℕ)) → C p
  uncurry f (x , y) = f x y

  pair-sum : (x y : ℕ) → uncurry _+_ (x , y) ≡ x + y
  pair-sum x y = refl

-- An irrelevant argument can be replaced by any value of its type. Its
-- variables are never definitely rigid, so (.x/fixtures/owned/rejected/
-- metas/irrelevant_rigid_argument.agda) cannot prune P x for an
-- irrelevant P, while a relevant Q x is pruned below. Inversion ignores
-- an irrelevant argument of the unknown, whatever term it is.
module IrrelevantArguments where
  data Q (n : ℕ) : Set where

  apply : {F : Set → Set} {X : Set} → F X → ℕ
  apply _ = zero

  relevant-argument : (x : ℕ) → ℕ → ℕ
  relevant-argument x n = apply {X = Q x} n

  apply-irrelevant : {F : .(n : ℕ) → Set} {x : ℕ} → F x → ℕ
  apply-irrelevant _ = zero

  irrelevant-variable : (x : ℕ) → Q x → ℕ
  irrelevant-variable x q = apply-irrelevant {x = x} q

  irrelevant-term : (y : ℕ) → Q y → ℕ
  irrelevant-term y q = apply-irrelevant {x = suc y} q

-- A stuck application is compared argument by argument, skipping an
-- argument that no clause uses (upstream polarity: Nonvariant). So
-- unused n x and unused n y agree, and the implicit argument of H in
-- .x/fixtures/owned/rejected/metas/nonvariant_argument.agda stays open.
module NonvariantArguments where
  unused : ℕ → ℕ → ℕ
  unused zero m = zero
  unused (suc n) m = n

  data R : ℕ → Set where

  same-unused : ∀ n x y → R (unused n x) → (R (unused n y) → Set) → Set
  same-unused n x y r k = k r

  through-let : ℕ → ℕ → ℕ
  through-let a zero = zero
  through-let a (suc n) = let m = n in m

  -- Lifting m captures a, but its body never uses that parameter.
  same-capture : ∀ x y n → through-let x n ≡ through-let y n
  same-capture x y n = refl

  Endo : Set → Set
  Endo A = A → A

  -- Abbreviating the last arrow leaves the same argument unused.
  -- The implicit version in rejected/metas/nonvariant_alias.agda
  -- must therefore leave the missing argument open.
  abbreviated : ℕ → Endo ℕ
  abbreviated zero m = zero
  abbreviated (suc n) m = n

  same-abbreviated : ∀ n x y → R (abbreviated n x) → R (abbreviated n y)
  same-abbreviated n x y r = r

-- Each remaining branch can only shorten the eligible prefix and
-- add argument uses. Model one bit of the masks at a time. A clause
-- contributes an eligibility bit and a use bit for the selected slot.
module PolaritySaturation where
  record Bits : Set where
    constructor bits
    field eligible used : Bool

  narrow : Bool → Bool → Bool
  narrow false _ = false
  narrow true b = b

  grow : Bool → Bool → Bool
  grow false b = b
  grow true _ = true

  combine : Bits → Bits → Bits
  combine (bits e u) (bits f v) = bits (narrow e f) (grow u v)

  unused : Bits → Bool
  unused (bits true false) = true
  unused _ = false

  scan : Bits → List Bits → Bits
  scan b [] = b
  scan b (c ∷ cs) = scan (combine b c) cs

  stable : ∀ b c → unused b ≡ false → unused (combine b c) ≡ false
  stable (bits false _) (bits _ _) _ = refl
  stable (bits true false) _ ()
  stable (bits true true) (bits false _) _ = refl
  stable (bits true true) (bits true _) _ = refl

  stop : ∀ b cs → unused b ≡ false → unused (scan b cs) ≡ false
  stop b [] none = none
  stop b (c ∷ cs) none = stop (combine b c) cs (stable b c none)

-- Fix the visible definitions and the alias policy of a top-level
-- analysis. Each solve adds one to the counter. Rollback restores an
-- earlier history together with its counter. Only the initial state
-- may publish, so two different speculative histories cannot share.
module PolarityScope {Solutions Head Mask : Set}
  (analyse : Solutions → Head → Mask) where
  data Changes (s : Solutions) : ℕ → Solutions → Set where
    initial : Changes s zero s
    solve : ∀ {n t u} → Changes s n t → Changes s (suc n) u

  cancel : ∀ {n m} → suc n ≡ suc m → n ≡ m
  cancel refl = refl

  no-extra : ∀ n k → n + k ≡ n → k ≡ zero
  no-extra zero k eq = eq
  no-extra (suc n) k eq = no-extra n k (cancel eq)

  reuse : ∀ {s t k} (n : ℕ) (f : Head) → Changes s k t → n + k ≡ n →
          analyse s f ≡ analyse t f
  reuse {k = k} n f changes eq with no-extra n k eq
  ... | refl with changes
  ...   | initial = refl

-- A generalized variable is a fixed unknown once its signature is
-- generalized: m + _ against m + n is stuck on it for good and compared
-- argument by argument.
module FrozenGeneralization where
  data Vec (A : Set) : ℕ → Set where
    [] : Vec A zero
    _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

  take : ∀ {A} m {n} → Vec A (m + n) → Vec A m
  take zero xs = []
  take (suc m) (x ∷ xs) = x ∷ take m xs

  private
    variable
      A : Set
      m : ℕ

  take-self : ∀ {n} (xs : Vec A (m + n)) → take m xs ≡ take m xs
  take-self xs = refl

-- An eta record result can agree with a stuck call at every field without
-- the scrutinees agreeing. A constructor return leaves this possibility open.
record ErasedResult : Set where
  constructor hide-result
  field
    .number : ℕ

select-result : Bool → ErasedResult → ErasedResult
select-result true value = value
select-result false value = value

eta-result : ∀ b → select-result true (hide-result 0) ≡
                   select-result b (hide-result 0)
eta-result b = refl

-- Substituting refl can leave exactly the stuck application on the other
-- side. Inferring that the first arguments are equal would lose a solution.
trans-returns-same-head : ∀ {A : Set} {x y : A} (p : x ≡ x) (q : x ≡ y) →
                          trans refl (trans p q) ≡ trans p q
trans-returns-same-head p q = refl

-- Records. A record with eta-equality is compared field by field against the
-- projections of the other side, and an irrelevant field is not compared at
-- all: every two values of it are equal.

record Box (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    .snd : B

-- A value is its constructor applied to its fields,
η : ∀ {A B : Set} (p : Box A B) .(b : B) → p ≡ (Box.fst p , b)
η p b = refl

-- so two values that agree on the relevant field are equal,
relevant-decides : ∀ {A B : Set} (a : A) .(b b′ : B) →
                   _≡_ {A = Box A B} (a , b) (a , b′)
relevant-decides a b b′ = refl

-- and that field is all there is to tell them apart.
ext : ∀ {A B : Set} (p q : Box A B) → Box.fst p ≡ Box.fst q → p ≡ q
ext (a , _) (.a , _) refl = refl

module FunctionSorts where
  open import Agda.Primitive using (Level; Setω; lsuc; _⊔_)

  -- An inner binder leaves the levels of outer variables in scope.
  independent : (a b : Level) → Set (lsuc (a ⊔ b))
  independent a b = ℕ → Set (a ⊔ b)

  -- A result that mentions the binder's level belongs to Setω.
  dependent : Setω
  dependent = (a : Level) → Set a

------------------------------------------------------------------------
-- The pattern fragment has exactly one solution

-- A metavariable may be solved from ?m x₀ … xₙ = t only when the spine is
-- distinct variables and t mentions no other variable. Then renaming t is
-- the one solution. Outside that fragment a solution may not exist, or
-- may not be the only one, so committing to one proves more than the
-- equation says.
--
-- The model is semantic. Variables take values in an arbitrary set V, a
-- term t is any function of the environment, and "t mentions only the
-- variables xs" means that t's value depends only on theirs. A solution is
-- a function of the spine's values (the metavariable is closed over its
-- own context, which the model leaves out). It proves that a solution
-- exists when t depends only on the spine, that two solutions agree on
-- every argument list of the spine's length when the spine is distinct,
-- and, on ℕ, that a constructor in the spine loses uniqueness and a
-- variable outside the spine leaves no solution. Repeated variables are
-- the examples `first` and `second` above. Syntax, the occurs check,
-- pruning, types, and postponement are not modelled; `rename.agda`
-- specifies how positions are found. This is a specification of the rule,
-- not a proof about `unify.ml`.

module PatternFragment {V : Set} (default : V) where
  data Empty : Set where

  Env : Set
  Env = ℕ → V

  data _∈_ (y : ℕ) : List ℕ → Set where
    here : ∀ {xs} → y ∈ (y ∷ xs)
    there : ∀ {x xs} → y ∈ xs → y ∈ (x ∷ xs)

  data Distinct : List ℕ → Set where
    [] : Distinct []
    _∷_ : ∀ {x xs} → (x ∈ xs → Empty) → Distinct xs → Distinct (x ∷ xs)

  map : Env → List ℕ → List V
  map ρ [] = []
  map ρ (x ∷ xs) = ρ x ∷ map ρ xs

  count : ∀ {A : Set} → List A → ℕ
  count [] = 0
  count (_ ∷ as) = suc (count as)

  -- t depends only on the variables xs.
  Within : List ℕ → (Env → V) → Set
  Within xs t = ∀ ρ ρ′ → (∀ y → y ∈ xs → ρ y ≡ ρ′ y) → t ρ ≡ t ρ′

  -- f solves ?m xs = t under every environment.
  Solves : List ℕ → (Env → V) → (List V → V) → Set
  Solves xs t f = ∀ ρ → f (map ρ xs) ≡ t ρ

  -- The environment that gives each spine variable its argument.
  assign : List ℕ → List V → Env
  assign (x ∷ xs) (v ∷ vs) y with y == x
  ... | true = v
  ... | false = assign xs vs y
  assign _ _ y = default

  sym : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
  sym refl = refl

  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero p = refl
  ==-sound (suc m) (suc n) p = cong suc (==-sound m n p)

  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  -- Renaming t is a solution: the arguments, read back, are the values.
  assign-map : ∀ ρ xs y → y ∈ xs → assign xs (map ρ xs) y ≡ ρ y
  assign-map ρ (x ∷ xs) y inside with y == x in at
  ... | true = cong ρ (sym (==-sound y x at))
  assign-map ρ (x ∷ xs) y here | false with trans (sym (==-refl y)) at
  ... | ()
  assign-map ρ (x ∷ xs) y (there inside) | false = assign-map ρ xs y inside

  rename : List ℕ → (Env → V) → List V → V
  rename xs t vs = t (assign xs vs)

  exists : ∀ xs t → Within xs t → Solves xs t (rename xs t)
  exists xs t within ρ = within (assign xs (map ρ xs)) ρ (assign-map ρ xs)

  -- With a distinct spine, every argument list is the spine's values in some
  -- environment, so two solutions agree everywhere.
  skip-head : ∀ x xs vs v y → (x ∈ xs → Empty) → y ∈ xs →
    assign (x ∷ xs) (v ∷ vs) y ≡ assign xs vs y
  skip-head x xs vs v y fresh inside with y == x in at
  ... | false = refl
  ... | true with ==-sound y x at
  ...   | refl with fresh inside
  ...     | ()

  map-cong : ∀ ρ ρ′ xs → (∀ y → y ∈ xs → ρ y ≡ ρ′ y) → map ρ xs ≡ map ρ′ xs
  map-cong ρ ρ′ [] agree = refl
  map-cong ρ ρ′ (x ∷ xs) agree =
    cong₂′ (agree x here) (map-cong ρ ρ′ xs (λ y inside → agree y (there inside)))
    where
    cong₂′ : ∀ {a b : V} {as bs : List V} → a ≡ b → as ≡ bs → (a ∷ as) ≡ (b ∷ bs)
    cong₂′ refl refl = refl

  suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-injective refl = refl

  map-assign : ∀ xs vs → Distinct xs → count vs ≡ count xs → map (assign xs vs) xs ≡ vs
  map-assign [] [] [] same = refl
  map-assign (x ∷ xs) (v ∷ vs) (fresh ∷ distinct) same
    rewrite ==-refl x =
    cong (v ∷_)
      (trans (map-cong (assign (x ∷ xs) (v ∷ vs)) (assign xs vs) xs
               (λ y inside → skip-head x xs vs v y fresh inside))
        (map-assign xs vs distinct (suc-injective same)))

  unique : ∀ xs t f g → Distinct xs → Solves xs t f → Solves xs t g →
    ∀ vs → count vs ≡ count xs → f vs ≡ g vs
  unique xs t f g distinct f-solves g-solves vs same =
    trans (cong f (sym (map-assign xs vs distinct same)))
      (trans (f-solves (assign xs vs))
        (trans (sym (g-solves (assign xs vs))) (cong g (map-assign xs vs distinct same))))

-- Outside the fragment, on ℕ. A constructor in the spine, ?m (suc x) = x,
-- says nothing about ?m 0: these two functions both solve it and differ.
pred₁ pred₂ : ℕ → ℕ
pred₁ zero = zero
pred₁ (suc n) = n
pred₂ zero = suc zero
pred₂ (suc n) = n

pred₁-solves : ∀ x → pred₁ (suc x) ≡ x
pred₁-solves x = refl

pred₂-solves : ∀ x → pred₂ (suc x) ≡ x
pred₂-solves x = refl

preds-differ : pred₁ zero ≡ pred₂ zero → zero ≡ suc zero
preds-differ p = p

-- A variable outside the spine, ?m x = y, has no solution at all.
data Never : Set where

outside : (f : ℕ → ℕ) → (∀ x y → f x ≡ y) → Never
outside f solves = absurd (trans (flip (solves 0 0)) (solves 0 1))
  where
  flip : ∀ {a b : ℕ} → a ≡ b → b ≡ a
  flip refl = refl
  absurd : 0 ≡ 1 → Never
  absurd ()

------------------------------------------------------------------------
-- The level order is sound

-- `level_leq` in `unify.ml` decides a ≤ b by normalizing a ⊔ b with
-- `level_maximum` and comparing it with b by `level_equal`. `sort_leq`
-- uses it when a constructor must fit in its datatype's sort, and the
-- rule that index types fit in the data sort without K will use it too.
--
-- A level in normal form is a constant and a list of atoms, each a
-- variable plus an offset; its value under an environment ρ is the
-- maximum of the constant and of ρ x + k over its atoms. `maximum` models
-- `level_maximum`: atoms of the right are inserted into the left, a shared
-- variable keeps the larger offset, and `make` drops a constant that some
-- offset reaches. `equal` models the equal-length case of `level_equal`
-- on distinct atoms. The native comparison checks both inclusions,
-- as modeled by LevelAtoms.mutual-equal-sound in eval.agda.
-- The section proves:
--
-- * `leq-sound`: if `leq a b` holds, then a ≤ b under every environment.
--   So a check built on `level_leq` never admits a larger sort.
-- * `leq-closed`: on closed levels, `leq` holds whenever c ≤ d.
-- * Examples evaluate `leq` on the sorts of Agda's large-index errors and
--   on sorts that fit, and `a-not-below-b` shows that rejecting Set a in
--   Set b is right: some environment makes a larger.
--
-- Completeness with variables, that `leq a b` holds whenever a ≤ b under
-- every environment, needs the normal-form invariants (distinct
-- variables, a constant above every offset or zero) and is not proved.
-- The model treats atoms as variables compared by number. It omits
-- metavariables, blocked atoms, and the special case of `level_maximum`
-- that puts a single new left atom in front instead of at the end, which
-- changes only an order that `level_equal` ignores. This is a
-- specification of the algorithm on the model, not a proof about
-- `unify.ml`.
module LevelOrder where
  data Empty : Set where

  data Either (A B : Set) : Set where
    left : A → Either A B
    right : B → Either A B

  cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
  cong-suc refl = refl

  max : ℕ → ℕ → ℕ
  max zero n = n
  max (suc m) zero = suc m
  max (suc m) (suc n) = suc (max m n)

  infix 4 _≤_ _∈_

  data _≤_ : ℕ → ℕ → Set where
    z≤n : ∀ {n} → zero ≤ n
    s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

  ≤-refl : ∀ n → n ≤ n
  ≤-refl zero = z≤n
  ≤-refl (suc n) = s≤s (≤-refl n)

  ≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  ≤-trans z≤n _ = z≤n
  ≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

  ≤-suc : ∀ n → n ≤ suc n
  ≤-suc zero = z≤n
  ≤-suc (suc n) = s≤s (≤-suc n)

  max-left : ∀ m n → m ≤ max m n
  max-left zero n = z≤n
  max-left (suc m) zero = ≤-refl (suc m)
  max-left (suc m) (suc n) = s≤s (max-left m n)

  max-right : ∀ m n → n ≤ max m n
  max-right zero n = ≤-refl n
  max-right (suc m) zero = z≤n
  max-right (suc m) (suc n) = s≤s (max-right m n)

  max-least : ∀ {m n k} → m ≤ k → n ≤ k → max m n ≤ k
  max-least {zero} _ q = q
  max-least {suc m} {zero} p _ = p
  max-least {suc m} {suc n} (s≤s p) (s≤s q) = s≤s (max-least p q)

  max-≤ : ∀ {m n} → m ≤ n → max m n ≡ n
  max-≤ {zero} _ = refl
  max-≤ {suc m} {suc n} (s≤s p) = cong-suc (max-≤ p)

  +-left : ∀ r {k j} → k ≤ j → r + k ≤ r + j
  +-left zero p = p
  +-left (suc r) p = s≤s (+-left r p)

  ≤-+ : ∀ r k → k ≤ r + k
  ≤-+ zero k = ≤-refl k
  ≤-+ (suc r) k = ≤-trans (≤-+ r k) (≤-suc (r + k))

  -- Levels in normal form and their values.
  record Atom : Set where
    constructor atom
    field
      var shift : ℕ

  record Lvl : Set where
    constructor lvl
    field
      constant : ℕ
      atoms : List Atom

  Env : Set
  Env = ℕ → ℕ

  value : Atom → Env → ℕ
  value (atom x k) ρ = ρ x + k

  sem* : List Atom → Env → ℕ
  sem* [] ρ = zero
  sem* (a ∷ as) ρ = max (value a ρ) (sem* as ρ)

  sem : Lvl → Env → ℕ
  sem (lvl c as) ρ = max c (sem* as ρ)

  -- The algorithm.
  infixr 6 _&&_
  infixr 5 _||_

  _&&_ : Bool → Bool → Bool
  true && b = b
  false && _ = false

  _||_ : Bool → Bool → Bool
  true || _ = true
  false || b = b

  _≤ᵇ_ : ℕ → ℕ → Bool
  zero ≤ᵇ _ = true
  suc m ≤ᵇ zero = false
  suc m ≤ᵇ suc n = m ≤ᵇ n

  step : Bool → ℕ → ℕ → List Atom → List Atom → ℕ → List Atom
  step true y j as rest k = atom y (max j k) ∷ as
  step false y j as rest k = atom y j ∷ rest

  insert : List Atom → ℕ → ℕ → List Atom
  insert [] x k = atom x k ∷ []
  insert (atom y j ∷ as) x k = step (x == y) y j as (insert as x k) k

  merge : List Atom → List Atom → List Atom
  merge as [] = as
  merge as (atom x k ∷ bs) = merge (insert as x k) bs

  covered : ℕ → List Atom → Bool
  covered c [] = false
  covered c (atom _ k ∷ as) = (c ≤ᵇ k) || covered c as

  choose : Bool → ℕ → List Atom → Lvl
  choose true c as = lvl zero as
  choose false c as = lvl c as

  make : ℕ → List Atom → Lvl
  make zero as = lvl zero as
  make (suc c) as = choose (covered (suc c) as) (suc c) as

  maximum : Lvl → Lvl → Lvl
  maximum (lvl c as) (lvl d bs) = make (max c d) (merge as bs)

  same-atom : Atom → Atom → Bool
  same-atom (atom x k) (atom y j) = (x == y) && (k == j)

  elem : Atom → List Atom → Bool
  elem a [] = false
  elem a (b ∷ bs) = same-atom a b || elem a bs

  all-in : List Atom → List Atom → Bool
  all-in [] bs = true
  all-in (a ∷ as) bs = elem a bs && all-in as bs

  size : List Atom → ℕ
  size [] = zero
  size (_ ∷ as) = suc (size as)

  equal : Lvl → Lvl → Bool
  equal (lvl c as) (lvl d bs) =
    (c == d) && (size as == size bs) && all-in as bs

  leq : Lvl → Lvl → Bool
  leq a b = equal (maximum a b) b

  -- Boolean and numeric facts.
  &&-left : ∀ {a b} → (a && b) ≡ true → a ≡ true
  &&-left {true} _ = refl
  &&-left {false} ()

  &&-right : ∀ {a b} → (a && b) ≡ true → b ≡ true
  &&-right {true} p = p
  &&-right {false} ()

  ||-cases : ∀ {a b} → (a || b) ≡ true → Either (a ≡ true) (b ≡ true)
  ||-cases {true} _ = left refl
  ||-cases {false} p = right p

  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero _ = refl
  ==-sound zero (suc n) ()
  ==-sound (suc m) zero ()
  ==-sound (suc m) (suc n) p = cong-suc (==-sound m n p)

  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  ≤ᵇ-sound : ∀ m n → (m ≤ᵇ n) ≡ true → m ≤ n
  ≤ᵇ-sound zero n _ = z≤n
  ≤ᵇ-sound (suc m) zero ()
  ≤ᵇ-sound (suc m) (suc n) p = s≤s (≤ᵇ-sound m n p)

  -- An atom below some atom of a list is below the list's value.
  data _∈_ {A : Set} (a : A) : List A → Set where
    here : ∀ {as} → a ∈ (a ∷ as)
    there : ∀ {b as} → a ∈ as → a ∈ (b ∷ as)

  member-≤ : ∀ {a as} ρ → a ∈ as → value a ρ ≤ sem* as ρ
  member-≤ {a} ρ (here {as}) = max-left (value a ρ) (sem* as ρ)
  member-≤ ρ (there {b} {as} m) =
    ≤-trans (member-≤ ρ m) (max-right (value b ρ) (sem* as ρ))

  record Below (a : Atom) (bs : List Atom) : Set where
    constructor below
    field
      {higher} : ℕ
      member : atom (Atom.var a) higher ∈ bs
      bound : Atom.shift a ≤ higher

  below-≤ : ∀ {a bs} ρ → Below a bs → value a ρ ≤ sem* bs ρ
  below-≤ {atom x k} ρ (below m le) = ≤-trans (+-left (ρ x) le) (member-≤ ρ m)

  below-there : ∀ {a b bs} → Below a bs → Below a (b ∷ bs)
  below-there (below m le) = below (there m) le

  self-below : ∀ {a as} → a ∈ as → Below a as
  self-below {atom x k} m = below m (≤-refl k)

  all-below : ∀ ρ as bs → (∀ a → a ∈ as → Below a bs) → sem* as ρ ≤ sem* bs ρ
  all-below ρ [] bs f = z≤n
  all-below ρ (a ∷ as) bs f =
    max-least (below-≤ ρ (f a here)) (all-below ρ as bs (λ b m → f b (there m)))

  -- Insertion and merging keep every atom below the result.
  step-keeps : ∀ {a} e y j as rest k → Below a (atom y j ∷ as) →
    (Below a as → Below a rest) → Below a (step e y j as rest k)
  step-keeps true y j as rest k (below here le) _ = below here (≤-trans le (max-left j k))
  step-keeps true y j as rest k (below (there m) le) _ = below (there m) le
  step-keeps false y j as rest k (below here le) _ = below here le
  step-keeps false y j as rest k (below (there m) le) f = below-there (f (below m le))

  insert-keeps : ∀ {a} as x k → Below a as → Below a (insert as x k)
  insert-keeps [] x k (below () _)
  insert-keeps (atom y j ∷ as) x k b =
    step-keeps (x == y) y j as (insert as x k) k b (insert-keeps as x k)

  merge-keeps : ∀ {a} as bs → Below a as → Below a (merge as bs)
  merge-keeps as [] b = b
  merge-keeps as (atom x k ∷ bs) b = merge-keeps (insert as x k) bs (insert-keeps as x k b)

  -- Choosing a constant keeps the atoms and covers the constant.
  make-atoms : ∀ c as ρ → sem* as ρ ≤ sem (make c as) ρ
  make-atoms zero as ρ = ≤-refl (sem* as ρ)
  make-atoms (suc c) as ρ = chosen (covered (suc c) as)
    where
      chosen : ∀ e → sem* as ρ ≤ sem (choose e (suc c) as) ρ
      chosen true = ≤-refl (sem* as ρ)
      chosen false = max-right (suc c) (sem* as ρ)

  covered-sound : ∀ c as ρ → covered c as ≡ true → c ≤ sem* as ρ
  covered-sound c [] ρ ()
  covered-sound c (atom x k ∷ as) ρ p with ||-cases {c ≤ᵇ k} p
  ... | left q =
    ≤-trans (≤ᵇ-sound c k q)
      (≤-trans (≤-+ (ρ x) k) (max-left (ρ x + k) (sem* as ρ)))
  ... | right q =
    ≤-trans (covered-sound c as ρ q) (max-right (ρ x + k) (sem* as ρ))

  make-constant : ∀ c as ρ → c ≤ sem (make c as) ρ
  make-constant zero as ρ = z≤n
  make-constant (suc c) as ρ = chosen (covered (suc c) as) (covered-sound (suc c) as ρ)
    where
      chosen : ∀ e → (e ≡ true → suc c ≤ sem* as ρ) →
        suc c ≤ sem (choose e (suc c) as) ρ
      chosen true f = f refl
      chosen false _ = max-left (suc c) (sem* as ρ)

  -- The left level is below the normalized maximum.
  maximum-above : ∀ a b ρ → sem a ρ ≤ sem (maximum a b) ρ
  maximum-above (lvl c as) (lvl d bs) ρ =
    max-least
      (≤-trans (max-left c d) (make-constant (max c d) (merge as bs) ρ))
      (≤-trans
        (all-below ρ as (merge as bs) (λ a m → merge-keeps as bs (self-below m)))
        (make-atoms (max c d) (merge as bs) ρ))

  -- An equal level is below the level it equals.
  exact : ∀ {x y k j bs} → x ≡ y → k ≡ j → Below (atom x k) (atom y j ∷ bs)
  exact {k = k} refl refl = below here (≤-refl k)

  elem-below : ∀ a bs → elem a bs ≡ true → Below a bs
  elem-below a [] ()
  elem-below (atom x k) (atom y j ∷ bs) p with ||-cases {(x == y) && (k == j)} p
  ... | left q =
    exact (==-sound x y (&&-left q)) (==-sound k j (&&-right {x == y} q))
  ... | right q = below-there (elem-below (atom x k) bs q)

  all-in-below : ∀ as bs → all-in as bs ≡ true → ∀ a → a ∈ as → Below a bs
  all-in-below (a ∷ as) bs p a here = elem-below a bs (&&-left p)
  all-in-below (b ∷ as) bs p a (there m) =
    all-in-below as bs (&&-right {elem b bs} p) a m

  ≤-max-≡ : ∀ {c d} s → c ≡ d → c ≤ max d s
  ≤-max-≡ {c} s refl = max-left c s

  equal-≤ : ∀ m b ρ → equal m b ≡ true → sem m ρ ≤ sem b ρ
  equal-≤ (lvl c ms) (lvl d bs) ρ p =
    max-least (≤-max-≡ (sem* bs ρ) (==-sound c d (&&-left p)))
      (≤-trans
        (all-below ρ ms bs
          (all-in-below ms bs
            (&&-right {size ms == size bs} (&&-right {c == d} p))))
        (max-right d (sem* bs ρ)))

  leq-sound : ∀ a b → leq a b ≡ true → ∀ ρ → sem a ρ ≤ sem b ρ
  leq-sound a b p ρ =
    ≤-trans (maximum-above a b ρ) (equal-≤ (maximum a b) b ρ p)

  -- On closed levels the order is decided completely.
  closed-equal : ∀ d → equal (make d []) (lvl d []) ≡ true
  closed-equal zero = refl
  closed-equal (suc d) rewrite ==-refl d = refl

  leq-closed : ∀ c d → c ≤ d → leq (lvl c []) (lvl d []) ≡ true
  leq-closed c d p rewrite max-≤ p = closed-equal d

  -- Sorts of indices and data types: Set and Set₁, Set a, Set (suc a),
  -- and Set b, with a numbered 0 and b numbered 1.
  set₀ set₁ set-a set-suc-a set-b : Lvl
  set₀ = lvl 0 []
  set₁ = lvl 1 []
  set-a = lvl 0 (atom 0 0 ∷ [])
  set-suc-a = lvl 0 (atom 0 1 ∷ [])
  set-b = lvl 0 (atom 1 0 ∷ [])

  -- `data Is : Set → Set` has an index type in Set₁; Agda reports
  -- NotLeqSort without K.
  _ : leq set₁ set₀ ≡ false
  _ = refl

  _ : leq set₀ set₀ ≡ true
  _ = refl

  -- `_≡_ {a} {A : Set a}` has an index type in Set a.
  _ : leq set-a set-a ≡ true
  _ = refl

  _ : leq set-a set-suc-a ≡ true
  _ = refl

  _ : leq set-suc-a set-a ≡ false
  _ = refl

  -- Set₁ fits Set (suc a): the constant 1 is dropped from 1 ⊔ (a + 1).
  _ : leq set₁ set-suc-a ≡ true
  _ = refl

  _ : maximum set₁ set-suc-a ≡ set-suc-a
  _ = refl

  _ : leq set-a set-b ≡ false
  _ = refl

  -- Rejecting Set a in Set b is right: a may exceed b.
  a-is-one : Env
  a-is-one zero = 1
  a-is-one (suc _) = 0

  one-not-≤-zero : suc zero ≤ zero → Empty
  one-not-≤-zero ()

  a-not-below-b : (∀ ρ → sem set-a ρ ≤ sem set-b ρ) → Empty
  a-not-below-b f = one-not-≤-zero (f a-is-one)

  -- Without K, every index type must fit in the data sort.
  fits : (without-K : Bool) → Lvl → List Lvl → Bool
  fits false d is = true
  fits true d [] = true
  fits true d (i ∷ is) = leq i d && fits true d is

  fits-sound : ∀ d is → fits true d is ≡ true →
    ∀ i → i ∈ is → ∀ ρ → sem i ρ ≤ sem d ρ
  fits-sound d (i ∷ is) p i here = leq-sound i d (&&-left p)
  fits-sound d (j ∷ is) p i (there m) =
    fits-sound d is (&&-right {leq j d} p) i m

  _ : fits true set₀ (set₁ ∷ []) ≡ false
  _ = refl

  _ : fits false set₀ (set₁ ∷ []) ≡ true
  _ = refl

  _ : fits true set-a (set-a ∷ set-a ∷ []) ≡ true
  _ = refl

------------------------------------------------------------------------
-- Reciprocal bounds on applied level metavariables

-- A bound postponed under fewer binders can meet the new bound if
-- both applications still read the same variables in the same order.
-- The two functions must then agree on every tuple of that arity.
module AppliedLevelBounds where
  open import Agda.Primitive using (lzero)
  open PatternFragment lzero using (Env; _∈_; map; map-cong; count; Distinct; unique; sym)

  Meta : Set
  Meta = List Level → Level

  -- Each assignment to the original variables can be extended to the
  -- other scope without changing a slot mentioned in the spine.
  Preserves : List ℕ → (Env → Env) → Set
  Preserves xs extend = ∀ ρ x → x ∈ xs → extend ρ x ≡ ρ x

  Bound : List ℕ → Meta → Meta → Env → Set
  Bound xs f g ρ = f (map ρ xs) ≡ (f (map ρ xs) ⊔ g (map ρ xs))

  module Meet (xs : List ℕ) (f g : Meta) (extend : Env → Env)
              (same : Preserves xs extend)
              (first : ∀ ρ → Bound xs f g ρ)
              (opposite : ∀ ρ → Bound xs g f (extend ρ)) where
    -- Matching the spines transports the opposite bound back through
    -- the additional binders. The join itself may be written backwards.
    restored : ∀ ρ → Bound xs g f ρ
    restored ρ with opposite ρ
    ... | eq rewrite map-cong (extend ρ) ρ xs (same ρ) = eq

    pointwise : ∀ ρ → f (map ρ xs) ≡ g (map ρ xs)
    pointwise ρ = ReciprocalLevels.antisymmetry (first ρ) (restored ρ)

    -- Distinctness lets us realize any tuple as the values of xs.
    -- No function extensionality or equality at other arities is needed.
    all-arguments : Distinct xs → ∀ vs → count vs ≡ count xs → f vs ≡ g vs
    all-arguments distinct =
      unique xs (λ ρ → f (map ρ xs)) f g distinct
        (λ ρ → refl) (λ ρ → sym (pointwise ρ))

  -- Conversely, identifying the two functions at the given arity
  -- satisfies either bound in any scope.
  arity : ∀ ρ xs → count (map ρ xs) ≡ count xs
  arity ρ [] = refl
  arity ρ (x ∷ xs) rewrite arity ρ xs = refl

  equal-bound : ∀ {a b : Level} → a ≡ b → a ≡ (a ⊔ b)
  equal-bound refl = refl

  satisfies : ∀ xs f g → (∀ vs → count vs ≡ count xs → f vs ≡ g vs) →
    ∀ ρ → Bound xs f g ρ
  satisfies xs f g agree ρ = equal-bound (agree (map ρ xs) (arity ρ xs))

-- Two counterexamples in the natural-number interpretation of levels.
-- Different projections can meet both bounds under every assignment
-- when the spines differ, or when a repeated slot hides their difference.
module UnmatchedLevelSpines where
  open PatternFragment zero using (Env; map; count)
  open LevelOrder using (max; max-≤; ≤-refl; Empty)

  left right : List ℕ → ℕ
  left [] = 0
  left (x ∷ _) = x
  right [] = 0
  right (_ ∷ xs) = left xs

  data Both (a b : ℕ) : Set where
    both : max a b ≡ a → max b a ≡ b → Both a b

  identical : ∀ a → Both a a
  identical a = both (max-≤ (≤-refl a)) (max-≤ (≤-refl a))

  exchanged : ∀ (ρ : Env) →
    Both (left (map ρ (0 ∷ 1 ∷ []))) (right (map ρ (1 ∷ 0 ∷ [])))
  exchanged ρ = identical (ρ 0)

  repeated : ∀ (ρ : Env) →
    Both (left (map ρ (0 ∷ 0 ∷ []))) (right (map ρ (0 ∷ 0 ∷ [])))
  repeated ρ = identical (ρ 0)

  disagree : (∀ vs → count vs ≡ 2 → left vs ≡ right vs) → Empty
  disagree equal with equal (0 ∷ 1 ∷ []) refl
  ... | ()

------------------------------------------------------------------------
-- Zero is the only addend that returns the other

-- `invert_successor_sum` in `unify.ml` solves `?x + m ≟ m`, with m a
-- variable, by assigning zero (record 0473). Committing to one solution is
-- sound only when the equation has no other; otherwise the checker would
-- fix a value that the program leaves open, as the pattern fragment
-- section explains. `zero-solves` and `only-zero` prove
-- that zero solves `x + m ≡ m` for every m and that no other x does, so
-- the assignment loses no solution whatever m later becomes.
--
-- The model is addition on ℕ with Agda's clauses. It does not model the
-- unifier, the forms it leaves open, such as `?x + suc m ≟ suc m`, or
-- metavariables; it is a specification of the rule, not a proof about
-- `unify.ml`.
module ZeroSum where
  data Empty : Set where

  suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-injective refl = refl

  +-suc : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc zero n = refl
  +-suc (suc m) n rewrite +-suc m n = refl

  -- A successor never returns its second addend.
  never-back : ∀ x m → suc (x + m) ≡ m → Empty
  never-back x zero ()
  never-back x (suc m) p rewrite +-suc x m = never-back x m (suc-injective p)

  zero-solves : ∀ m → zero + m ≡ m
  zero-solves m = refl

  only-zero : ∀ x m → x + m ≡ m → x ≡ zero
  only-zero zero m _ = refl
  only-zero (suc x) m p with never-back x m p
  ... | ()

------------------------------------------------------------------------
-- The level order is complete on simple levels

-- `LevelOrder` proves `leq` sound for every normal-form level and complete
-- for closed ones. This section proves it complete for the levels of
-- `Set n` and `Set (ℓ + k)`: a constant, or one variable plus an offset,
-- the sorts that most datatype and index declarations use. On these,
-- `leq a b` holds exactly when a ≤ b in every environment
-- (`simple-complete` with `leq-sound`). `Holds` lists the cases: two
-- constants in order, a constant at most the offset of a shifted
-- variable, and one variable with a larger offset. A shifted variable is
-- never below a constant, and two different variables are unordered;
-- `order-holds` finds the environment that shows it. Levels with several
-- variables, or a variable and a constant together, are not covered here.
-- This is a specification of the algorithm on the model, not a proof
-- about `unify.ml`.
module LevelCompleteness where
  open LevelOrder using
    (Empty; max; _≤_; z≤n; s≤s; ≤-trans; max-≤; Lvl; lvl; atom; Env; sem; _≤ᵇ_; leq; ==-sound
    ; ==-refl; leq-closed)

  data Simple : Lvl → Set where
    constant : ∀ n → Simple (lvl n [])
    shifted : ∀ x k → Simple (lvl 0 (atom x k ∷ []))

  data Holds : Lvl → Lvl → Set where
    nn : ∀ {c d} → c ≤ d → Holds (lvl c []) (lvl d [])
    nx : ∀ {c y j} → c ≤ j → Holds (lvl c []) (lvl 0 (atom y j ∷ []))
    xx : ∀ {x k j} → k ≤ j → Holds (lvl 0 (atom x k ∷ [])) (lvl 0 (atom x j ∷ []))

  ≤ᵇ-complete : ∀ {m n} → m ≤ n → (m ≤ᵇ n) ≡ true
  ≤ᵇ-complete z≤n = refl
  ≤ᵇ-complete (s≤s p) = ≤ᵇ-complete p

  -- The check accepts every pair that `Holds` relates.
  holds-leq : ∀ {a b} → Holds a b → leq a b ≡ true
  holds-leq (nn {c} {d} p) = leq-closed c d p
  holds-leq (nx {zero} {y} {j} p) rewrite ==-refl y | ==-refl j = refl
  holds-leq (nx {suc c} {y} {j} p)
    rewrite ≤ᵇ-complete p | ==-refl y | ==-refl j = refl
  holds-leq (xx {x} {k} {j} p)
    rewrite ==-refl x | max-≤ p | ==-refl x | ==-refl j = refl

  -- An environment that gives x the value v and every other variable 0.
  pick : Bool → ℕ → ℕ
  pick true v = v
  pick false v = zero

  at : ℕ → ℕ → Env
  at x v y = pick (x == y) v

  at-here : ∀ x v → at x v x ≡ v
  at-here x v rewrite ==-refl x = refl

  at-other : ∀ x y v → (x == y) ≡ false → at x v y ≡ zero
  at-other x y v p rewrite p = refl

  max-zero : ∀ c → max c zero ≡ c
  max-zero zero = refl
  max-zero (suc c) = refl

  sem-shifted : ∀ x k ρ → sem (lvl 0 (atom x k ∷ [])) ρ ≡ ρ x + k
  sem-shifted x k ρ = max-zero (ρ x + k)

  ≤-≡ : ∀ {a b c d} → a ≡ b → c ≡ d → a ≤ c → b ≤ d
  ≤-≡ refl refl p = p

  not-suc-≤ : ∀ n → suc n ≤ n → Empty
  not-suc-≤ zero ()
  not-suc-≤ (suc n) (s≤s p) = not-suc-≤ n p

  ≤-+-left : ∀ m k → m ≤ (m + k)
  ≤-+-left zero k = z≤n
  ≤-+-left (suc m) k = s≤s (≤-+-left m k)

  absurd : {A : Set} → Empty → A
  absurd ()

  -- Two variables ordered in every environment are the same variable.
  same-var : ∀ x y k j → (∀ v → (v + k) ≤ (at x v y + j)) → x ≡ y
  same-var x y k j f = by-cases (x == y) refl
    where
      by-cases : ∀ b → (x == y) ≡ b → x ≡ y
      by-cases true p = ==-sound x y p
      by-cases false p =
        absurd (not-suc-≤ j
          (≤-trans (≤-+-left (suc j) k)
            (≤-≡ refl (cong (λ n → n + j) (at-other x y (suc j) p)) (f (suc j)))))

  -- The check's answers are the order's on simple levels.
  order-holds : ∀ {a b} → Simple a → Simple b → (∀ ρ → sem a ρ ≤ sem b ρ) → Holds a b
  order-holds (constant c) (constant d) f =
    nn (≤-≡ (max-zero c) (max-zero d) (f (λ _ → zero)))
  order-holds (constant c) (shifted y j) f =
    nx (≤-≡ (max-zero c) (sem-shifted y j (λ _ → zero)) (f (λ _ → zero)))
  order-holds (shifted x k) (constant d) f =
    absurd (not-suc-≤ d (≤-trans (≤-+-left (suc d) k)
      (≤-≡ (trans (sem-shifted x k (at x (suc d))) (cong (λ v → v + k) (at-here x (suc d))))
        (max-zero d) (f (at x (suc d))))))
  order-holds (shifted x k) (shifted y j) f
    with same-var x y k j (λ v →
      ≤-≡ (trans (sem-shifted x k (at x v)) (cong (λ w → w + k) (at-here x v)))
        (sem-shifted y j (at x v)) (f (at x v)))
  ... | refl = xx (≤-≡ (max-zero k) (max-zero j) (f (λ _ → zero)))

  simple-complete : ∀ {a b} → Simple a → Simple b →
    (∀ ρ → sem a ρ ≤ sem b ρ) → leq a b ≡ true
  simple-complete sa sb f = holds-leq (order-holds sa sb f)

------------------------------------------------------------------------
-- The level order is complete on normal forms

-- `LevelCompleteness` covers a constant or one shifted variable. This
-- section covers every level in normal form, including several variables
-- and a variable with a constant, as in `Set (ℓ ⊔ 1)` or `Set (a ⊔ b)`.
-- A level is normal when its variables are distinct and `make` leaves its
-- constant in place: the constant is zero or above every offset. On normal
-- levels, `leq a b` holds exactly when a ≤ b in every environment
-- (`normal-complete` with `leq-sound`).
--
-- The proof has two halves. `atom-below` reads the semantic order back
-- into structure: each atom of a has an atom of b with the same variable
-- and an offset at least as large, which an environment that sends that
-- variable high would otherwise refute. `merge-inv` then follows the
-- merge one inserted atom at a time and shows that the merged atoms are
-- exactly b's atoms, so `equal` compares equal sizes and finds every atom.
--
-- Normality is an assumption about the levels that evaluation produces;
-- this section does not prove that `level_maximum` in `eval.ml` returns
-- normal levels. Two non-normal levels with the same value can be
-- refused: the duplicated atom below survives the merge and changes the
-- size. This is a specification of the algorithm on the model, not a
-- proof about `unify.ml`.
module LevelNormalCompleteness where
  open LevelOrder using
    (Empty; Either; left; right; cong-suc; max; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc
    ; max-left; max-right; max-least; max-≤; +-left; Atom; atom; Lvl; lvl; Env; sem*; sem
    ; _||_; _≤ᵇ_; step; insert; merge; covered; choose; make; same-atom; elem; all-in; size
    ; equal; leq; ==-sound; ==-refl; ≤ᵇ-sound; _∈_; here; there; member-≤; Below; below-there
    ; self-below; all-below; covered-sound; below)
  open LevelCompleteness using
    (≤ᵇ-complete; at; at-here; at-other; max-zero; ≤-≡; not-suc-≤; ≤-+-left; absurd)
  open ZeroSum using (+-suc)

  _ : leq (lvl 0 (atom 0 0 ∷ atom 0 0 ∷ [])) (lvl 0 (atom 0 0 ∷ [])) ≡ false
  _ = refl

  sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  zero-env : Env
  zero-env _ = zero

  data Distinct : List Atom → Set where
    none : Distinct []
    cons : ∀ {x k as} → (∀ {j} → atom x j ∈ as → Empty) → Distinct as →
      Distinct (atom x k ∷ as)

  record Normal (l : Lvl) : Set where
    constructor normal
    field
      apart : Distinct (Lvl.atoms l)
      settled : make (Lvl.constant l) (Lvl.atoms l) ≡ l

  -- Numeric and boolean facts.
  ≤-antisym : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
  ≤-antisym z≤n z≤n = refl
  ≤-antisym (s≤s p) (s≤s q) = cong-suc (≤-antisym p q)

  ≤ᵇ-false : ∀ m n → (m ≤ᵇ n) ≡ false → suc n ≤ m
  ≤ᵇ-false zero n ()
  ≤ᵇ-false (suc m) zero _ = s≤s z≤n
  ≤ᵇ-false (suc m) (suc n) p = s≤s (≤ᵇ-false m n p)

  peel : ∀ {m n} → suc m ≤ suc n → m ≤ n
  peel (s≤s p) = p

  max-cases : ∀ {n} a b → n ≤ max a b → Either (n ≤ a) (n ≤ b)
  max-cases zero b p = right p
  max-cases (suc a) zero p = left p
  max-cases {zero} (suc a) (suc b) p = left z≤n
  max-cases {suc n} (suc a) (suc b) (s≤s p) with max-cases a b p
  ... | left q = left (s≤s q)
  ... | right q = right (s≤s q)

  ||-true : ∀ b → (b || true) ≡ true
  ||-true true = refl
  ||-true false = refl

  ||-false-left : ∀ {a b} → (a || b) ≡ false → a ≡ false
  ||-false-left {false} _ = refl
  ||-false-left {true} ()

  ||-false-right : ∀ {a b} → (a || b) ≡ false → b ≡ false
  ||-false-right {false} p = p
  ||-false-right {true} ()

  clash : ∀ {A : Set} {b : Bool} → b ≡ false → b ≡ true → A
  clash refl ()

  -- Each atom of a is below an atom of b with the same variable, or some
  -- environment puts a above b.
  data Under (x k : ℕ) : List Atom → Set where
    end : Under x k []
    apart-var : ∀ {y j bs} → (x == y) ≡ false → Under x k bs → Under x k (atom y j ∷ bs)
    lower : ∀ {j bs} → suc j ≤ k → Under x k bs → Under x k (atom x j ∷ bs)

  same-var : ∀ {x k j bs} → Either (Below (atom x k) bs) (Under x k bs) →
    ∀ e → (k ≤ᵇ j) ≡ e →
    Either (Below (atom x k) (atom x j ∷ bs)) (Under x k (atom x j ∷ bs))
  same-var {k = k} {j} _ true p = left (below here (≤ᵇ-sound k j p))
  same-var (left q) false _ = left (below-there q)
  same-var {k = k} {j} (right u) false p = right (lower (≤ᵇ-false k j p) u)

  next-var : ∀ {x k y j bs} → Either (Below (atom x k) bs) (Under x k bs) →
    ∀ e → (x == y) ≡ e →
    Either (Below (atom x k) (atom y j ∷ bs)) (Under x k (atom y j ∷ bs))
  next-var {x} {k} {y} {j} r true p with ==-sound x y p
  ... | refl = same-var r (k ≤ᵇ j) refl
  next-var (left q) false _ = left (below-there q)
  next-var (right u) false p = right (apart-var p u)

  below? : ∀ x k bs → Either (Below (atom x k) bs) (Under x k bs)
  below? x k [] = right end
  below? x k (atom y j ∷ bs) = next-var (below? x k bs) (x == y) refl

  -- Sending x to v above every offset of bs puts bs below v + k.
  under-< : ∀ {x k bs} v → Under x k bs → suc (sem* bs zero-env) ≤ v →
    suc (sem* bs (at x v)) ≤ v + k
  under-< {k = k} v end h = ≤-trans h (≤-+-left v k)
  under-< {x} {k} {atom y j ∷ bs} v (apart-var p u) h =
    max-least
      (≤-≡ (cong (λ w → suc (w + j)) (sym (at-other x y v p))) refl
        (≤-trans (≤-trans (s≤s (max-left j (sem* bs zero-env))) h) (≤-+-left v k)))
      (under-< v u (≤-trans (s≤s (max-right j (sem* bs zero-env))) h))
  under-< {x} {k} {atom _ j ∷ bs} v (lower q u) h =
    max-least
      (≤-≡ (trans (+-suc v j) (cong (λ w → suc (w + j)) (sym (at-here x v)))) refl
        (+-left v q))
      (under-< v u (≤-trans (s≤s (max-right j (sem* bs zero-env))) h))

  escape : ∀ c as d bs {x k} → (∀ ρ → sem (lvl c as) ρ ≤ sem (lvl d bs) ρ) →
    atom x k ∈ as → Under x k bs → Empty
  escape c as d bs {x} {k} f m u =
    not-suc-≤ (v + k) (≤-trans (s≤s high) (≤-trans (s≤s (f ρ)) low))
    where
      v = suc (max d (sem* bs zero-env))
      ρ = at x v
      high : v + k ≤ sem (lvl c as) ρ
      high = ≤-≡ (cong (λ w → w + k) (at-here x v)) refl
        (≤-trans (member-≤ ρ m) (max-right c (sem* as ρ)))
      low : suc (sem (lvl d bs) ρ) ≤ v + k
      low = max-least
        (≤-trans (s≤s (max-left d (sem* bs zero-env))) (≤-+-left v k))
        (under-< v u (s≤s (max-right d (sem* bs zero-env))))

  atom-below : ∀ c as d bs → (∀ ρ → sem (lvl c as) ρ ≤ sem (lvl d bs) ρ) →
    ∀ {a} → a ∈ as → Below a bs
  atom-below c as d bs f {atom x k} m with below? x k bs
  ... | left q = q
  ... | right u = absurd (escape c as d bs f m u)

  -- Insertion: what it keeps, what it adds, and that variables stay distinct.
  data Inserted (x k : ℕ) (L : List Atom) : Atom → Set where
    new : Inserted x k L (atom x k)
    bumped : ∀ {j} → atom x j ∈ L → Inserted x k L (atom x (max j k))
    old : ∀ {a} → a ∈ L → Inserted x k L a

  lift : ∀ {x k L b a} → Inserted x k L a → Inserted x k (b ∷ L) a
  lift new = new
  lift (bumped m) = bumped (there m)
  lift (old m) = old (there m)

  bump : ∀ {x z i k L} → x ≡ z → Inserted x k (atom z i ∷ L) (atom z (max i k))
  bump refl = bumped here

  step-members : ∀ e {x z i k L rest a} → (x == z) ≡ e →
    a ∈ step e z i L rest k → (a ∈ rest → Inserted x k L a) →
    Inserted x k (atom z i ∷ L) a
  step-members true {x} {z} p here _ = bump (==-sound x z p)
  step-members true p (there m) _ = old (there m)
  step-members false p here _ = old here
  step-members false p (there m) f = lift (f m)

  insert-members : ∀ L x k {a} → a ∈ insert L x k → Inserted x k L a
  insert-members [] x k here = new
  insert-members [] x k (there ())
  insert-members (atom z i ∷ L) x k m =
    step-members (x == z) refl m (insert-members L x k)

  hit-true : ∀ {x y j k L} rest → x ≡ y →
    (∀ {i} → atom x i ∈ (atom y j ∷ L) → i ≤ k) → atom x k ∈ step true y j L rest k
  hit-true rest refl h rewrite max-≤ (h here) = here

  insert-hit : ∀ L x k → (∀ {i} → atom x i ∈ L → i ≤ k) → atom x k ∈ insert L x k
  insert-hit [] x k h = here
  insert-hit (atom y j ∷ L) x k h = go (x == y) refl
    where
      go : ∀ e → (x == y) ≡ e → atom x k ∈ step e y j L (insert L x k) k
      go true p = hit-true (insert L x k) (==-sound x y p) h
      go false _ = there (insert-hit L x k (λ m → h (there m)))

  step-other : ∀ e {x y j z i} L rest k → (x == y) ≡ false → (x == z) ≡ e →
    atom y j ∈ (atom z i ∷ L) → (atom y j ∈ L → atom y j ∈ rest) →
    atom y j ∈ step e z i L rest k
  step-other true L rest k p q here _ = clash p q
  step-other true L rest k p q (there m) _ = there m
  step-other false L rest k p q here _ = here
  step-other false L rest k p q (there m) f = there (f m)

  insert-other : ∀ L x k {y j} → (x == y) ≡ false → atom y j ∈ L →
    atom y j ∈ insert L x k
  insert-other [] x k p ()
  insert-other (atom z i ∷ L) x k {y} {j} p m =
    step-other (x == z) {x} {y} {j} {z} {i} L (insert L x k) k p refl m (insert-other L x k p)

  ==-false : ∀ {x z} → (x == z) ≡ false → x ≡ z → Empty
  ==-false {x} p refl = clash p (==-refl x)

  fresh-gone : ∀ {z x k L j} → (x == z) ≡ false → (∀ {i} → atom z i ∈ L → Empty) →
    Inserted x k L (atom z j) → Empty
  fresh-gone {z} p f new = ==-false {z} p refl
  fresh-gone {z} p f (bumped _) = ==-false {z} p refl
  fresh-gone p f (old n) = f n

  step-distinct : ∀ e {x z i k L rest} → (x == z) ≡ e → Distinct (atom z i ∷ L) →
    (Distinct L → Distinct rest) → (∀ {j} → atom z j ∈ rest → Inserted x k L (atom z j)) →
    Distinct (step e z i L rest k)
  step-distinct true _ (cons f d) _ _ = cons f d
  step-distinct false p (cons f d) g members =
    cons (λ m → fresh-gone p f (members m)) (g d)

  insert-distinct : ∀ L x k → Distinct L → Distinct (insert L x k)
  insert-distinct [] x k _ = cons {x} {k} {[]} (λ ()) none
  insert-distinct (atom z i ∷ L) x k d =
    step-distinct (x == z) refl d (insert-distinct L x k) (insert-members L x k)

  -- A variable has one offset in a list of distinct variables.
  same-offset : ∀ {B x y j h} → Distinct B → atom x j ∈ B → atom y h ∈ B → x ≡ y → j ≡ h
  same-offset (cons _ _) here here _ = refl
  same-offset (cons f _) here (there m) refl = absurd (f m)
  same-offset (cons f _) (there m) here refl = absurd (f m)
  same-offset (cons _ d) (there m) (there n) e = same-offset d m n e

  unique : ∀ {B x j h} → Distinct B → atom x j ∈ B → atom x h ∈ B → j ≡ h
  unique d m n = same-offset d m n refl

  -- Merging b's atoms into a's, one at a time. B is b's atom list, L the
  -- merged list so far, and rest the atoms still to insert.
  record Inv (B L rest : List Atom) : Set where
    field
      apart : Distinct L
      bounded : ∀ {a} → a ∈ L → Below a B
      kept : ∀ {a} → a ∈ B → Either (a ∈ L) (a ∈ rest)
      within : ∀ {a} → a ∈ rest → a ∈ B

  capped : ∀ {B L x k} → Distinct B → (∀ {a} → a ∈ L → Below a B) →
    atom x k ∈ B → ∀ {i} → atom x i ∈ L → i ≤ k
  capped dB bd mk mi with bd mi
  ... | below m le = ≤-≡ refl (unique dB m mk) le

  raised : ∀ {B L x k a} → Distinct B → (∀ {a} → a ∈ L → Below a B) →
    atom x k ∈ B → Inserted x k L a → Below a B
  raised dB bd mk new = self-below mk
  raised dB bd mk (bumped mi) = below mk (max-least (capped dB bd mk mi) (≤-refl _))
  raised dB bd mk (old m) = bd m

  keep-old : ∀ {B L x k y j} → Distinct B → (∀ {a} → a ∈ L → Below a B) →
    atom x k ∈ B → atom y j ∈ B → atom y j ∈ L →
    ∀ e → (x == y) ≡ e → atom y j ∈ insert L x k
  keep-old {L = L} {x} {k} {y} dB bd mk mb ml true p with ==-sound x y p
  ... | refl rewrite unique dB mb mk = insert-hit L x k (capped dB bd mk)
  keep-old {L = L} {x} {k} dB bd mk mb ml false p = insert-other L x k p ml

  keep : ∀ {B L x k rest a} → Distinct B → (∀ {a} → a ∈ L → Below a B) →
    atom x k ∈ B → a ∈ B → Either (a ∈ L) (a ∈ (atom x k ∷ rest)) →
    Either (a ∈ insert L x k) (a ∈ rest)
  keep {x = x} {a = atom y j} dB bd mk mb (left ml) =
    left (keep-old dB bd mk mb ml (x == y) refl)
  keep {L = L} {x} {k} dB bd mk mb (right here) =
    left (insert-hit L x k (capped dB bd mk))
  keep dB bd mk mb (right (there m)) = right m

  insert-inv : ∀ {B L x k rest} → Distinct B → Inv B L (atom x k ∷ rest) →
    Inv B (insert L x k) rest
  insert-inv {B} {L} {x} {k} dB i = record
    { apart = insert-distinct L x k (Inv.apart i)
    ; bounded = λ m → raised dB (Inv.bounded i) mk (insert-members L x k m)
    ; kept = λ m → keep dB (Inv.bounded i) mk m (Inv.kept i m)
    ; within = λ m → Inv.within i (there m)
    }
    where
      mk = Inv.within i here

  merge-inv : ∀ {B} → Distinct B → ∀ L rest → Inv B L rest → Inv B (merge L rest) []
  merge-inv dB L [] i = i
  merge-inv dB L (atom x k ∷ rest) i = merge-inv dB (insert L x k) rest (insert-inv dB i)

  -- At the end the merged atoms are exactly B's.
  merged-in : ∀ {B L} → Inv B L [] → ∀ {a} → a ∈ L → a ∈ B
  merged-in i {atom y j} m with Inv.bounded i m
  ... | below mb le with Inv.kept i mb
  ...   | left ml rewrite unique (Inv.apart i) m ml = mb
  ...   | right ()

  merged-has : ∀ {B L} → Inv B L [] → ∀ {a} → a ∈ B → a ∈ L
  merged-has i m with Inv.kept i m
  ... | left ml = ml
  ... | right ()

  -- Two lists that contain each other, with distinct entries, have one size.
  drop : ∀ {a : Atom} {M} → a ∈ M → List Atom
  drop {M = _ ∷ M} here = M
  drop {M = b ∷ _} (there m) = b ∷ drop m

  drop-size : ∀ {a M} (m : a ∈ M) → size M ≡ suc (size (drop m))
  drop-size here = refl
  drop-size (there m) = cong suc (drop-size m)

  drop-keeps : ∀ {a b M} (m : a ∈ M) → b ∈ M → Either (b ≡ a) (b ∈ drop m)
  drop-keeps here here = left refl
  drop-keeps here (there n) = right n
  drop-keeps (there m) here = right here
  drop-keeps (there m) (there n) with drop-keeps m n
  ... | left e = left e
  ... | right k = right (there k)

  size-≤ : ∀ {L M} → Distinct L → (∀ {a} → a ∈ L → a ∈ M) → size L ≤ size M
  size-≤ {[]} _ _ = z≤n
  size-≤ {atom x k ∷ L} (cons f d) sub =
    ≤-≡ refl (sym (drop-size (sub here))) (s≤s (size-≤ d inner))
    where
      inner : ∀ {a} → a ∈ L → a ∈ drop (sub here)
      inner m with drop-keeps (sub here) (sub (there m))
      ... | left refl = absurd (f m)
      ... | right n = n

  -- equal finds each atom.
  elem-complete : ∀ {a bs} → a ∈ bs → elem a bs ≡ true
  elem-complete {atom x k} here rewrite ==-refl x | ==-refl k = refl
  elem-complete {a} {b ∷ bs} (there m) rewrite elem-complete m = ||-true (same-atom a b)

  all-in-complete : ∀ L {bs} → (∀ {a} → a ∈ L → a ∈ bs) → all-in L bs ≡ true
  all-in-complete [] _ = refl
  all-in-complete (a ∷ L) sub
    rewrite elem-complete (sub here) = all-in-complete L (λ m → sub (there m))

  -- The constant: covered decides whether an offset reaches it.
  covered-complete : ∀ n M → suc n ≤ sem* M zero-env → covered (suc n) M ≡ true
  covered-complete n [] ()
  covered-complete n (atom y k ∷ M) p with max-cases k (sem* M zero-env) p
  ... | left q rewrite ≤ᵇ-complete q = refl
  ... | right q rewrite covered-complete n M q = ||-true (suc n ≤ᵇ k)

  covered-bound : ∀ d M → covered (suc d) M ≡ false → sem* M zero-env ≤ d
  covered-bound d [] _ = z≤n
  covered-bound d (atom y k ∷ M) p =
    max-least (peel (≤ᵇ-false (suc d) k (||-false-left p)))
      (covered-bound d M (||-false-right {suc d ≤ᵇ k} p))

  zero-suc : ∀ {n} → zero ≡ suc n → Empty
  zero-suc ()

  uncovered : ∀ d bs → make (suc d) bs ≡ lvl (suc d) bs → covered (suc d) bs ≡ false
  uncovered d bs = go (covered (suc d) bs) refl
    where
      go : ∀ e → covered (suc d) bs ≡ e → choose e (suc d) bs ≡ lvl (suc d) bs →
        covered (suc d) bs ≡ false
      go true _ e = absurd (zero-suc (cong Lvl.constant e))
      go false p _ = p

  -- With the same atoms, the merged constant settles to b's.
  constant-settles : ∀ c d L bs → make d bs ≡ lvl d bs →
    sem* L zero-env ≤ sem* bs zero-env → sem* bs zero-env ≤ sem* L zero-env →
    c ≤ max d (sem* bs zero-env) → make (max c d) L ≡ lvl d L
  constant-settles zero zero L bs _ _ _ _ = refl
  constant-settles (suc c) zero L bs _ _ up p
    rewrite covered-complete c L (≤-trans p up) = refl
  constant-settles c (suc d) L bs s down _ p
    rewrite max-≤ (≤-trans p (max-least (≤-refl (suc d))
      (≤-trans (covered-bound d bs (uncovered d bs s)) (≤-suc d)))) =
    go (covered (suc d) L) refl
    where
      go : ∀ e → covered (suc d) L ≡ e → choose e (suc d) L ≡ lvl (suc d) L
      go true q = absurd (not-suc-≤ d (≤-trans (covered-sound (suc d) L zero-env q)
        (≤-trans down (covered-bound d bs (uncovered d bs s)))))
      go false _ = refl

  settle-equal : ∀ {m d L bs} → m ≡ lvl d L → size L ≡ size bs →
    all-in L bs ≡ true → equal m (lvl d bs) ≡ true
  settle-equal {d = d} {bs = bs} refl s a
    rewrite ==-refl d | s | ==-refl (size bs) | a = refl

  normal-complete : ∀ {a b} → Normal a → Normal b →
    (∀ ρ → sem a ρ ≤ sem b ρ) → leq a b ≡ true
  normal-complete {lvl c as} {lvl d bs} (normal da _) (normal db sb) f =
    settle-equal
      (constant-settles c d L bs sb
        (all-below zero-env L bs (λ _ m → self-below (merged-in i m)))
        (all-below zero-env bs L (λ _ m → self-below (merged-has i m)))
        (≤-trans (max-left c (sem* as zero-env)) (f zero-env)))
      (≤-antisym (size-≤ (Inv.apart i) (merged-in i)) (size-≤ db (merged-has i)))
      (all-in-complete L (merged-in i))
    where
      L = merge as bs
      i : Inv bs L []
      i = merge-inv db as bs record
        { apart = da
        ; bounded = atom-below c as d bs f
        ; kept = right
        ; within = λ m → m
        }

  -- Two variables, and a variable with a constant.
  set-a⊔b set-b⊔a set-a⊔1 set-a⊔2 set-suc-a⊔b : Lvl
  set-a⊔b = lvl 0 (atom 0 0 ∷ atom 1 0 ∷ [])
  set-b⊔a = lvl 0 (atom 1 0 ∷ atom 0 0 ∷ [])
  set-a⊔1 = lvl 1 (atom 0 0 ∷ [])
  set-a⊔2 = lvl 2 (atom 0 0 ∷ [])
  set-suc-a⊔b = lvl 0 (atom 0 1 ∷ atom 1 0 ∷ [])

  _ : leq set-a⊔b set-b⊔a ≡ true
  _ = refl

  _ : leq set-a⊔1 set-a⊔2 ≡ true
  _ = refl

  _ : leq set-a⊔2 set-a⊔1 ≡ false
  _ = refl

  _ : leq set-a⊔b set-suc-a⊔b ≡ true
  _ = refl

------------------------------------------------------------------------
-- Interval conversion compares disjunctive normal forms

-- `unify_interval` decides an equation between two interval expressions
-- as upstream's `compareInterval` does. `interval_form` turns each side
-- into a disjunction of conjunctions of literals, an atom with a polarity:
-- negation moves inwards, ∧ distributes over ∨, and ∨ concatenates.
-- `interval_below l r` holds when every clause of l contains all the
-- literals of some clause of r. The two sides are equal when each is
-- below the other.
--
-- The model reads an expression in the four-element De Morgan algebra
-- `M`, with 0 < a, b < 1, a and b incomparable, and ~a = a, ~b = b. M
-- generates the variety of De Morgan algebras (Kalman, 1958), so two
-- expressions are equal in the free De Morgan algebra on their atoms
-- exactly when they agree under every valuation of the atoms in M. This
-- fact is cited, not proved. The section proves:
--
-- * `form-sound`: a normal form has the value of its expression.
-- * `below-sound`: `below l r` gives ⟦l⟧ ≤ ⟦r⟧ under every valuation, so
--   `convertible-sound` gives equal values when both directions hold.
-- * `below-complete`: when `below l r` fails, a clause of l has no clause
--   of r among its literals. The valuation `split` built from that clause
--   separates the two sides, so `convertible-complete` gives the converse.
-- * Evaluated: `i ∨ ~ i` is not `i1` and `i ∧ ~ i` is not `i0`; the
--   valuation i = a shows it.
--
-- Atoms are numbered and compared by number, where `unify.ml` compares
-- them by conversion. The model omits metavariables, postponement, the
-- step budget, and which mismatches are final. It is a specification of
-- the algorithm, not a refinement proof of `unify.ml`.
module IntervalConversion where
  infixr 6 _&&_
  infixr 5 _||_

  _&&_ : Bool → Bool → Bool
  true && b = b
  false && _ = false

  _||_ : Bool → Bool → Bool
  true || _ = true
  false || b = b

  not : Bool → Bool
  not true = false
  not false = true

  -- The four-element De Morgan algebra.
  data M : Set where
    o a b l : M

  infixr 6 _⊓ᵐ_
  infixr 5 _⊔ᵐ_

  _⊓ᵐ_ : M → M → M
  o ⊓ᵐ _ = o
  l ⊓ᵐ y = y
  a ⊓ᵐ o = o
  a ⊓ᵐ a = a
  a ⊓ᵐ b = o
  a ⊓ᵐ l = a
  b ⊓ᵐ o = o
  b ⊓ᵐ a = o
  b ⊓ᵐ b = b
  b ⊓ᵐ l = b

  _⊔ᵐ_ : M → M → M
  o ⊔ᵐ y = y
  l ⊔ᵐ _ = l
  a ⊔ᵐ o = a
  a ⊔ᵐ a = a
  a ⊔ᵐ b = l
  a ⊔ᵐ l = l
  b ⊔ᵐ o = b
  b ⊔ᵐ a = l
  b ⊔ᵐ b = b
  b ⊔ᵐ l = l

  ¬ᵐ : M → M
  ¬ᵐ o = l
  ¬ᵐ a = a
  ¬ᵐ b = b
  ¬ᵐ l = o

  eqM : M → M → Bool
  eqM o o = true
  eqM a a = true
  eqM b b = true
  eqM l l = true
  eqM _ _ = false

  eqM-sound : ∀ x y → eqM x y ≡ true → x ≡ y
  eqM-sound o o _ = refl
  eqM-sound a a _ = refl
  eqM-sound b b _ = refl
  eqM-sound l l _ = refl
  eqM-sound o a ()
  eqM-sound o b ()
  eqM-sound o l ()
  eqM-sound a o ()
  eqM-sound a b ()
  eqM-sound a l ()
  eqM-sound b o ()
  eqM-sound b a ()
  eqM-sound b l ()
  eqM-sound l o ()
  eqM-sound l a ()
  eqM-sound l b ()

  -- Laws of M, checked over all of its elements.
  every : (M → Bool) → Bool
  every p = p o && p a && p b && p l

  &&-left : ∀ {x y} → (x && y) ≡ true → x ≡ true
  &&-left {true} _ = refl
  &&-left {false} ()

  &&-right : ∀ {x y} → (x && y) ≡ true → y ≡ true
  &&-right {true} p = p
  &&-right {false} ()

  every-sound : ∀ p → every p ≡ true → ∀ x → p x ≡ true
  every-sound p e o = &&-left e
  every-sound p e a = &&-left (&&-right {p o} e)
  every-sound p e b = &&-left (&&-right {p a} (&&-right {p o} e))
  every-sound p e l = &&-right {p b} (&&-right {p a} (&&-right {p o} e))

  law1 : ∀ (f g : M → M) → every (λ x → eqM (f x) (g x)) ≡ true → ∀ x → f x ≡ g x
  law1 f g e x = eqM-sound (f x) (g x) (every-sound (λ x → eqM (f x) (g x)) e x)

  law2 : ∀ (f g : M → M → M) → every (λ x → every (λ y → eqM (f x y) (g x y))) ≡ true →
    ∀ x y → f x y ≡ g x y
  law2 f g e x y =
    eqM-sound (f x y) (g x y)
      (every-sound (λ y → eqM (f x y) (g x y))
        (every-sound (λ x → every (λ y → eqM (f x y) (g x y))) e x) y)

  law3 : ∀ (f g : M → M → M → M) →
    every (λ x → every (λ y → every (λ z → eqM (f x y z) (g x y z)))) ≡ true →
    ∀ x y z → f x y z ≡ g x y z
  law3 f g e x y z =
    eqM-sound (f x y z) (g x y z)
      (every-sound (λ z → eqM (f x y z) (g x y z))
        (every-sound (λ y → every (λ z → eqM (f x y z) (g x y z)))
          (every-sound (λ x → every (λ y → every (λ z → eqM (f x y z) (g x y z)))) e x)
          y)
        z)

  ⊓ᵐ-assoc : ∀ x y z → (x ⊓ᵐ y) ⊓ᵐ z ≡ x ⊓ᵐ (y ⊓ᵐ z)
  ⊓ᵐ-assoc = law3 (λ x y z → (x ⊓ᵐ y) ⊓ᵐ z) (λ x y z → x ⊓ᵐ (y ⊓ᵐ z)) refl

  ⊔ᵐ-assoc : ∀ x y z → (x ⊔ᵐ y) ⊔ᵐ z ≡ x ⊔ᵐ (y ⊔ᵐ z)
  ⊔ᵐ-assoc = law3 (λ x y z → (x ⊔ᵐ y) ⊔ᵐ z) (λ x y z → x ⊔ᵐ (y ⊔ᵐ z)) refl

  ⊓ᵐ-distrib-left : ∀ x y z → x ⊓ᵐ (y ⊔ᵐ z) ≡ (x ⊓ᵐ y) ⊔ᵐ (x ⊓ᵐ z)
  ⊓ᵐ-distrib-left = law3 (λ x y z → x ⊓ᵐ (y ⊔ᵐ z)) (λ x y z → (x ⊓ᵐ y) ⊔ᵐ (x ⊓ᵐ z)) refl

  ⊓ᵐ-distrib-right : ∀ x y z → (y ⊔ᵐ z) ⊓ᵐ x ≡ (y ⊓ᵐ x) ⊔ᵐ (z ⊓ᵐ x)
  ⊓ᵐ-distrib-right = law3 (λ x y z → (y ⊔ᵐ z) ⊓ᵐ x) (λ x y z → (y ⊓ᵐ x) ⊔ᵐ (z ⊓ᵐ x)) refl

  ⊓ᵐ-unit : ∀ x → x ⊓ᵐ l ≡ x
  ⊓ᵐ-unit = law1 (λ x → x ⊓ᵐ l) (λ x → x) refl

  ⊔ᵐ-unit : ∀ x → x ⊔ᵐ o ≡ x
  ⊔ᵐ-unit = law1 (λ x → x ⊔ᵐ o) (λ x → x) refl

  ⊓ᵐ-zero : ∀ x → x ⊓ᵐ o ≡ o
  ⊓ᵐ-zero = law1 (λ x → x ⊓ᵐ o) (λ _ → o) refl

  ¬-⊓ᵐ : ∀ x y → ¬ᵐ (x ⊓ᵐ y) ≡ ¬ᵐ x ⊔ᵐ ¬ᵐ y
  ¬-⊓ᵐ = law2 (λ x y → ¬ᵐ (x ⊓ᵐ y)) (λ x y → ¬ᵐ x ⊔ᵐ ¬ᵐ y) refl

  ¬-⊔ᵐ : ∀ x y → ¬ᵐ (x ⊔ᵐ y) ≡ ¬ᵐ x ⊓ᵐ ¬ᵐ y
  ¬-⊔ᵐ = law2 (λ x y → ¬ᵐ (x ⊔ᵐ y)) (λ x y → ¬ᵐ x ⊓ᵐ ¬ᵐ y) refl

  ¬-¬ : ∀ x → ¬ᵐ (¬ᵐ x) ≡ x
  ¬-¬ = law1 (λ x → ¬ᵐ (¬ᵐ x)) (λ x → x) refl

  ⊔ᵐ-comm : ∀ x y → x ⊔ᵐ y ≡ y ⊔ᵐ x
  ⊔ᵐ-comm = law2 (λ x y → x ⊔ᵐ y) (λ x y → y ⊔ᵐ x) refl

  ⊔ᵐ-distrib : ∀ x y z → x ⊔ᵐ (y ⊓ᵐ z) ≡ (x ⊔ᵐ y) ⊓ᵐ (x ⊔ᵐ z)
  ⊔ᵐ-distrib = law3 (λ x y z → x ⊔ᵐ (y ⊓ᵐ z)) (λ x y z → (x ⊔ᵐ y) ⊓ᵐ (x ⊔ᵐ z)) refl

  -- The order of M.
  infix 4 _≤_
  _≤_ : M → M → Set
  x ≤ y = x ⊔ᵐ y ≡ y

  sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
  cong₂ f refl refl = refl

  ≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
  ≤-trans {x} {y} {z} p q =
    trans (cong (x ⊔ᵐ_) (sym q)) (trans (sym (⊔ᵐ-assoc x y z)) (trans (cong (_⊔ᵐ z) p) q))

  ≤-antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≡ y
  ≤-antisym {x} {y} p q = trans (sym q) (trans (⊔ᵐ-comm y x) p)

  ≤-lub : ∀ {x y z} → x ≤ z → y ≤ z → x ⊔ᵐ y ≤ z
  ≤-lub {x} {y} {z} p q = trans (⊔ᵐ-assoc x y z) (trans (cong (x ⊔ᵐ_) q) p)

  ≤-glb : ∀ {x y z} → z ≤ x → z ≤ y → z ≤ x ⊓ᵐ y
  ≤-glb {x} {y} {z} p q = trans (⊔ᵐ-distrib z x y) (cong₂ _⊓ᵐ_ p q)

  ≤-left : ∀ x y → x ≤ x ⊔ᵐ y
  ≤-left = law2 (λ x y → x ⊔ᵐ (x ⊔ᵐ y)) (λ x y → x ⊔ᵐ y) refl

  ≤-right : ∀ x y → y ≤ x ⊔ᵐ y
  ≤-right = law2 (λ x y → y ⊔ᵐ (x ⊔ᵐ y)) (λ x y → x ⊔ᵐ y) refl

  ⊓ᵐ-left : ∀ x y → x ⊓ᵐ y ≤ x
  ⊓ᵐ-left = law2 (λ x y → (x ⊓ᵐ y) ⊔ᵐ x) (λ x y → x) refl

  ⊓ᵐ-right : ∀ x y → x ⊓ᵐ y ≤ y
  ⊓ᵐ-right = law2 (λ x y → (x ⊓ᵐ y) ⊔ᵐ y) (λ x y → y) refl

  ≤-top : ∀ x → x ≤ l
  ≤-top = law1 (λ x → x ⊔ᵐ l) (λ _ → l) refl

  -- Interval expressions and their values.
  infixr 6 _∧_
  infixr 5 _∨_

  data I : Set where
    i0 i1 : I
    atom : ℕ → I
    _∧_ _∨_ : I → I → I
    ~_ : I → I

  ⟦_⟧ : I → (ℕ → M) → M
  ⟦ i0 ⟧ ρ = o
  ⟦ i1 ⟧ ρ = l
  ⟦ atom x ⟧ ρ = ρ x
  ⟦ e ∧ f ⟧ ρ = ⟦ e ⟧ ρ ⊓ᵐ ⟦ f ⟧ ρ
  ⟦ e ∨ f ⟧ ρ = ⟦ e ⟧ ρ ⊔ᵐ ⟦ f ⟧ ρ
  ⟦ ~ e ⟧ ρ = ¬ᵐ (⟦ e ⟧ ρ)

  -- Normal forms: disjunctions of conjunctions of literals.
  data Lit : Set where
    lit : ℕ → Bool → Lit

  Clause Form : Set
  Clause = List Lit
  Form = List Clause

  infixr 5 _++_
  _++_ : ∀ {A : Set} → List A → List A → List A
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  polar : Bool → M → M
  polar true x = x
  polar false x = ¬ᵐ x

  literal : (ℕ → M) → Lit → M
  literal ρ (lit x p) = polar p (ρ x)

  clause : (ℕ → M) → Clause → M
  clause ρ [] = l
  clause ρ (t ∷ c) = literal ρ t ⊓ᵐ clause ρ c

  value : (ℕ → M) → Form → M
  value ρ [] = o
  value ρ (c ∷ f) = clause ρ c ⊔ᵐ value ρ f

  prefix : Clause → Form → Form
  prefix c [] = []
  prefix c (d ∷ g) = (c ++ d) ∷ prefix c g

  meet : Form → Form → Form
  meet [] g = []
  meet (c ∷ f) g = prefix c g ++ meet f g

  -- `interval_form`.
  form : I → Bool → Form
  form i0 true = []
  form i0 false = [] ∷ []
  form i1 true = [] ∷ []
  form i1 false = []
  form (atom x) p = (lit x p ∷ []) ∷ []
  form (~ e) p = form e (not p)
  form (e ∧ f) true = meet (form e true) (form f true)
  form (e ∧ f) false = form e false ++ form f false
  form (e ∨ f) true = form e true ++ form f true
  form (e ∨ f) false = meet (form e false) (form f false)

  value-++ : ∀ ρ f g → value ρ (f ++ g) ≡ value ρ f ⊔ᵐ value ρ g
  value-++ ρ [] g = refl
  value-++ ρ (c ∷ f) g =
    trans (cong (clause ρ c ⊔ᵐ_) (value-++ ρ f g))
      (sym (⊔ᵐ-assoc (clause ρ c) (value ρ f) (value ρ g)))

  clause-++ : ∀ ρ c d → clause ρ (c ++ d) ≡ clause ρ c ⊓ᵐ clause ρ d
  clause-++ ρ [] d = refl
  clause-++ ρ (t ∷ c) d =
    trans (cong (literal ρ t ⊓ᵐ_) (clause-++ ρ c d))
      (sym (⊓ᵐ-assoc (literal ρ t) (clause ρ c) (clause ρ d)))

  value-prefix : ∀ ρ c g → value ρ (prefix c g) ≡ clause ρ c ⊓ᵐ value ρ g
  value-prefix ρ c [] = sym (⊓ᵐ-zero (clause ρ c))
  value-prefix ρ c (d ∷ g) =
    trans (cong₂ _⊔ᵐ_ (clause-++ ρ c d) (value-prefix ρ c g))
      (sym (⊓ᵐ-distrib-left (clause ρ c) (clause ρ d) (value ρ g)))

  value-meet : ∀ ρ f g → value ρ (meet f g) ≡ value ρ f ⊓ᵐ value ρ g
  value-meet ρ [] g = refl
  value-meet ρ (c ∷ f) g =
    trans (value-++ ρ (prefix c g) (meet f g))
      (trans (cong₂ _⊔ᵐ_ (value-prefix ρ c g) (value-meet ρ f g))
        (sym (⊓ᵐ-distrib-right (value ρ g) (clause ρ c) (value ρ f))))

  single : ∀ x → (x ⊓ᵐ l) ⊔ᵐ o ≡ x
  single x = trans (⊔ᵐ-unit (x ⊓ᵐ l)) (⊓ᵐ-unit x)

  -- A normal form has the value of its expression.
  form-sound : ∀ e p ρ → value ρ (form e p) ≡ polar p (⟦ e ⟧ ρ)
  form-sound i0 true ρ = refl
  form-sound i0 false ρ = refl
  form-sound i1 true ρ = refl
  form-sound i1 false ρ = refl
  form-sound (atom x) p ρ = single (polar p (ρ x))
  form-sound (~ e) true ρ = form-sound e false ρ
  form-sound (~ e) false ρ = trans (form-sound e true ρ) (sym (¬-¬ (⟦ e ⟧ ρ)))
  form-sound (e ∧ f) true ρ =
    trans (value-meet ρ (form e true) (form f true))
      (cong₂ _⊓ᵐ_ (form-sound e true ρ) (form-sound f true ρ))
  form-sound (e ∧ f) false ρ =
    trans (value-++ ρ (form e false) (form f false))
      (trans (cong₂ _⊔ᵐ_ (form-sound e false ρ) (form-sound f false ρ))
        (sym (¬-⊓ᵐ (⟦ e ⟧ ρ) (⟦ f ⟧ ρ))))
  form-sound (e ∨ f) true ρ =
    trans (value-++ ρ (form e true) (form f true))
      (cong₂ _⊔ᵐ_ (form-sound e true ρ) (form-sound f true ρ))
  form-sound (e ∨ f) false ρ =
    trans (value-meet ρ (form e false) (form f false))
      (trans (cong₂ _⊓ᵐ_ (form-sound e false ρ) (form-sound f false ρ))
        (sym (¬-⊔ᵐ (⟦ e ⟧ ρ) (⟦ f ⟧ ρ))))

  -- `interval_below`.
  same-polarity : Bool → Bool → Bool
  same-polarity true q = q
  same-polarity false q = not q

  lit-eq : Lit → Lit → Bool
  lit-eq (lit x p) (lit y q) = (x == y) && same-polarity p q

  has : Lit → Clause → Bool
  has t [] = false
  has t (s ∷ c) = lit-eq t s || has t c

  within : Clause → Clause → Bool
  within [] c = true
  within (t ∷ d) c = has t c && within d c

  some : Clause → Form → Bool
  some c [] = false
  some c (d ∷ g) = within d c || some c g

  below : Form → Form → Bool
  below [] g = true
  below (c ∷ f) g = some c g && below f g

  convertible : I → I → Bool
  convertible e f = below (form e true) (form f true) && below (form f true) (form e true)

  -- Its answers are sound.
  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero _ = refl
  ==-sound (suc m) (suc n) p = cong suc (==-sound m n p)

  polarity-sound : ∀ p q → same-polarity p q ≡ true → p ≡ q
  polarity-sound true true _ = refl
  polarity-sound false false _ = refl
  polarity-sound true false ()
  polarity-sound false true ()

  lit-eq-sound : ∀ t s → lit-eq t s ≡ true → t ≡ s
  lit-eq-sound (lit x p) (lit y q) e =
    cong₂ lit (==-sound x y (&&-left e)) (polarity-sound p q (&&-right {x == y} e))

  ||-elim : ∀ {A : Set} x {y} → (x || y) ≡ true → (x ≡ true → A) → (y ≡ true → A) → A
  ||-elim true _ f _ = f refl
  ||-elim false e _ g = g e

  has-sound : ∀ ρ t c → has t c ≡ true → clause ρ c ≤ literal ρ t
  has-sound ρ t [] ()
  has-sound ρ t (s ∷ c) e =
    ||-elim (lit-eq t s) e
      (λ q → found (lit-eq-sound t s q))
      (λ q → ≤-trans (⊓ᵐ-right (literal ρ s) (clause ρ c)) (has-sound ρ t c q))
    where
      found : t ≡ s → clause ρ (s ∷ c) ≤ literal ρ t
      found refl = ⊓ᵐ-left (literal ρ t) (clause ρ c)

  within-sound : ∀ ρ d c → within d c ≡ true → clause ρ c ≤ clause ρ d
  within-sound ρ [] c _ = ≤-top (clause ρ c)
  within-sound ρ (t ∷ d) c e =
    ≤-glb (has-sound ρ t c (&&-left e)) (within-sound ρ d c (&&-right {has t c} e))

  some-sound : ∀ ρ c g → some c g ≡ true → clause ρ c ≤ value ρ g
  some-sound ρ c [] ()
  some-sound ρ c (d ∷ g) e =
    ||-elim (within d c) e
      (λ q → ≤-trans (within-sound ρ d c q) (≤-left (clause ρ d) (value ρ g)))
      (λ q → ≤-trans (some-sound ρ c g q) (≤-right (clause ρ d) (value ρ g)))

  below-sound : ∀ ρ f g → below f g ≡ true → value ρ f ≤ value ρ g
  below-sound ρ [] g _ = refl
  below-sound ρ (c ∷ f) g e =
    ≤-lub (some-sound ρ c g (&&-left e)) (below-sound ρ f g (&&-right {some c g} e))

  convertible-sound : ∀ e f → convertible e f ≡ true → ∀ ρ → ⟦ e ⟧ ρ ≡ ⟦ f ⟧ ρ
  convertible-sound e f c ρ =
    trans (sym (form-sound e true ρ))
      (trans
        (≤-antisym (below-sound ρ (form e true) (form f true) (&&-left c))
          (below-sound ρ (form f true) (form e true)
            (&&-right {below (form e true) (form f true)} c)))
        (form-sound f true ρ))

  -- Completeness. A lattice map h from M onto two values lets a clause's
  -- literals be true and every other literal false.
  h : M → Bool
  h o = false
  h a = true
  h b = false
  h l = true

  eqB : Bool → Bool → Bool
  eqB true q = q
  eqB false q = not q

  eqB-sound : ∀ p q → eqB p q ≡ true → p ≡ q
  eqB-sound true true _ = refl
  eqB-sound false false _ = refl
  eqB-sound true false ()
  eqB-sound false true ()

  h-⊓ᵐ : ∀ x y → h (x ⊓ᵐ y) ≡ (h x && h y)
  h-⊓ᵐ x y =
    eqB-sound _ _
      (every-sound (λ y → eqB (h (x ⊓ᵐ y)) (h x && h y))
        (every-sound (λ x → every (λ y → eqB (h (x ⊓ᵐ y)) (h x && h y))) refl x) y)

  h-⊔ᵐ : ∀ x y → h (x ⊔ᵐ y) ≡ (h x || h y)
  h-⊔ᵐ x y =
    eqB-sound _ _
      (every-sound (λ y → eqB (h (x ⊔ᵐ y)) (h x || h y))
        (every-sound (λ x → every (λ y → eqB (h (x ⊔ᵐ y)) (h x || h y))) refl x) y)

  -- The value of x: a when both literals of x are in the clause, b when
  -- neither is, and otherwise the endpoint that makes the present one true.
  pick : Bool → Bool → M
  pick true true = a
  pick false false = b
  pick true false = l
  pick false true = o

  split : Clause → ℕ → M
  split c x = pick (has (lit x true) c) (has (lit x false) c)

  h-positive : ∀ p q → h (pick p q) ≡ p
  h-positive true true = refl
  h-positive false false = refl
  h-positive true false = refl
  h-positive false true = refl

  h-negative : ∀ p q → h (¬ᵐ (pick p q)) ≡ q
  h-negative true true = refl
  h-negative false false = refl
  h-negative true false = refl
  h-negative false true = refl

  h-literal : ∀ c t → h (literal (split c) t) ≡ has t c
  h-literal c (lit x true) = h-positive (has (lit x true) c) (has (lit x false) c)
  h-literal c (lit x false) = h-negative (has (lit x true) c) (has (lit x false) c)

  h-clause : ∀ c d → h (clause (split c) d) ≡ within d c
  h-clause c [] = refl
  h-clause c (t ∷ d) =
    trans (h-⊓ᵐ (literal (split c) t) (clause (split c) d))
      (cong₂ _&&_ (h-literal c t) (h-clause c d))

  h-value : ∀ c g → h (value (split c) g) ≡ some c g
  h-value c [] = refl
  h-value c (d ∷ g) =
    trans (h-⊔ᵐ (clause (split c) d) (value (split c) g))
      (cong₂ _||_ (h-clause c d) (h-value c g))

  -- A clause holds all of its own literals.
  ||-true : ∀ x → (x || true) ≡ true
  ||-true true = refl
  ||-true false = refl

  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  lit-eq-refl : ∀ t → lit-eq t t ≡ true
  lit-eq-refl (lit x true) rewrite ==-refl x = refl
  lit-eq-refl (lit x false) rewrite ==-refl x = refl

  has-there : ∀ t s c → has t c ≡ true → has t (s ∷ c) ≡ true
  has-there t s c e rewrite e = ||-true (lit-eq t s)

  within-there : ∀ s d c → within d c ≡ true → within d (s ∷ c) ≡ true
  within-there s [] c _ = refl
  within-there s (t ∷ d) c e
    rewrite has-there t s c (&&-left e) = within-there s d c (&&-right {has t c} e)

  within-self : ∀ c → within c c ≡ true
  within-self [] = refl
  within-self (t ∷ c) rewrite lit-eq-refl t = within-there t c c (within-self c)

  data Empty : Set where

  data Either′ (A B : Set) : Set where
    left′ : A → Either′ A B
    right′ : B → Either′ A B

  record Separator (f g : Form) : Set where
    constructor separator
    field
      {clause-of} : Clause
      holds : some clause-of f ≡ true
      misses : some clause-of g ≡ false

  &&-false : ∀ x {y} → (x && y) ≡ false → Either′ (x ≡ false) (y ≡ false)
  &&-false true e = right′ e
  &&-false false _ = left′ refl

  some-self : ∀ c f → some c (c ∷ f) ≡ true
  some-self c f rewrite within-self c = refl

  some-there : ∀ c d f → some c f ≡ true → some c (d ∷ f) ≡ true
  some-there c d f e rewrite e = ||-true (within d c)

  separator-there : ∀ {c f g} → Separator f g → Separator (c ∷ f) g
  separator-there {c} {f} (separator {d} h m) = separator (some-there d c f h) m

  below-separator : ∀ f g → below f g ≡ false → Separator f g
  below-separator [] g ()
  below-separator (c ∷ f) g e with &&-false (some c g) e
  ... | left′ m = separator (some-self c f) m
  ... | right′ r = separator-there (below-separator f g r)

  clash : ∀ {x : Bool} → x ≡ true → x ≡ false → Empty
  clash refl ()

  -- A failed `below` has a valuation that separates the two sides.
  below-complete : ∀ f g → (∀ ρ → value ρ f ≡ value ρ g) → below f g ≡ true
  below-complete f g same = settle (below f g) refl
    where
      settle : ∀ r → below f g ≡ r → r ≡ true
      settle true _ = refl
      settle false e with below-separator f g e
      ... | separator {c} holds misses =
        absurd (clash
          (trans (sym (h-value c g))
            (trans (sym (cong h (same (split c)))) (trans (h-value c f) holds)))
          misses)
        where
          absurd : ∀ {A : Set} → Empty → A
          absurd ()

  convertible-complete : ∀ e f → (∀ ρ → ⟦ e ⟧ ρ ≡ ⟦ f ⟧ ρ) → convertible e f ≡ true
  convertible-complete e f same
    rewrite below-complete (form e true) (form f true)
              (λ ρ → trans (form-sound e true ρ) (trans (same ρ) (sym (form-sound f true ρ))))
          | below-complete (form f true) (form e true)
              (λ ρ → trans (form-sound f true ρ) (trans (sym (same ρ)) (sym (form-sound e true ρ))))
    = refl

  -- `i ∨ ~ i` is not `i1`, and `i ∧ ~ i` is not `i0`.
  _ : convertible (atom 0 ∨ ~ atom 0) i1 ≡ false
  _ = refl

  _ : convertible (atom 0 ∧ ~ atom 0) i0 ≡ false
  _ = refl

  _ : ⟦ atom 0 ∨ ~ atom 0 ⟧ (λ _ → a) ≡ a
  _ = refl

  -- De Morgan's laws and distributivity are conversions.
  _ : convertible (~ (atom 0 ∧ atom 1)) (~ atom 0 ∨ ~ atom 1) ≡ true
  _ = refl

  _ : convertible (atom 0 ∧ (atom 1 ∨ atom 2)) ((atom 0 ∧ atom 1) ∨ (atom 0 ∧ atom 2)) ≡ true
  _ = refl

  _ : convertible (atom 0 ∨ (atom 0 ∧ atom 1)) (atom 0) ≡ true
  _ = refl

  -- Compare interval-valued sections on the two faces of a path.
  -- Only the selected dimension is fixed. The remaining coordinates,
  -- including a fresh composition variable, stay arbitrary.
  module PathBoundary where
    replace : (ℕ → I) → I → I
    replace σ i0 = i0
    replace σ i1 = i1
    replace σ (atom x) = σ x
    replace σ (e ∧ f) = replace σ e ∧ replace σ f
    replace σ (e ∨ f) = replace σ e ∨ replace σ f
    replace σ (~ e) = ~ replace σ e

    replace-sound : ∀ σ ρ τ → (∀ x → ⟦ σ x ⟧ ρ ≡ τ x) →
                    ∀ e → ⟦ replace σ e ⟧ ρ ≡ ⟦ e ⟧ τ
    replace-sound σ ρ τ ok i0 = refl
    replace-sound σ ρ τ ok i1 = refl
    replace-sound σ ρ τ ok (atom x) = ok x
    replace-sound σ ρ τ ok (e ∧ f) =
      cong₂ _⊓ᵐ_ (replace-sound σ ρ τ ok e) (replace-sound σ ρ τ ok f)
    replace-sound σ ρ τ ok (e ∨ f) =
      cong₂ _⊔ᵐ_ (replace-sound σ ρ τ ok e) (replace-sound σ ρ τ ok f)
    replace-sound σ ρ τ ok (~ e) = cong ¬ᵐ (replace-sound σ ρ τ ok e)

    fix : ℕ → I → ℕ → I
    fix x v y with x == y
    ... | true = v
    ... | false = atom y

    fixed : ∀ x v ρ → ⟦ v ⟧ ρ ≡ ρ x → ∀ y → ⟦ fix x v y ⟧ ρ ≡ ρ y
    fixed x v ρ eq y with x == y in hit
    ... | true = trans eq (cong ρ (==-sound x y hit))
    ... | false = refl

    at : ℕ → I → I → I → Bool
    at x v e f = convertible (replace (fix x v) e) (replace (fix x v) f)

    at-sound : ∀ x v e f → at x v e f ≡ true →
               ∀ ρ → ⟦ v ⟧ ρ ≡ ρ x → ⟦ e ⟧ ρ ≡ ⟦ f ⟧ ρ
    at-sound x v e f ok ρ eq =
      trans (sym (replace-sound (fix x v) ρ ρ (fixed x v ρ eq) e))
        (trans (convertible-sound (replace (fix x v) e) (replace (fix x v) f) ok ρ)
          (replace-sound (fix x v) ρ ρ (fixed x v ρ eq) f))

    On : M → Set
    On i = (i ⊔ᵐ ¬ᵐ i) ≡ l

    endpoint : ∀ {A : Set} i → On i → (o ≡ i → A) → (l ≡ i → A) → A
    endpoint o _ lo hi = lo refl
    endpoint a ()
    endpoint b ()
    endpoint l _ lo hi = hi refl

    OnBoundary : ℕ → I → I → Set
    OnBoundary x e f = ∀ ρ → On (ρ x) → ⟦ e ⟧ ρ ≡ ⟦ f ⟧ ρ

    both : ℕ → I → I → Bool
    both x e f = at x i0 e f && at x i1 e f

    sound : ∀ x e f → both x e f ≡ true → OnBoundary x e f
    sound x e f ok ρ on = endpoint (ρ x) on
      (at-sound x i0 e f (&&-left ok) ρ)
      (at-sound x i1 e f (&&-right {at x i0 e f} ok) ρ)

    at-complete : ∀ x v e f → (∀ ρ → On (⟦ v ⟧ ρ)) → OnBoundary x e f → at x v e f ≡ true
    at-complete x v e f on same = convertible-complete (replace σ e) (replace σ f) proof
      where
      σ = fix x v
      τ : (ℕ → M) → ℕ → M
      τ ρ y = ⟦ σ y ⟧ ρ

      covered : ∀ ρ → On (τ ρ x)
      covered ρ rewrite ==-refl x = on ρ

      proof : ∀ ρ → ⟦ replace σ e ⟧ ρ ≡ ⟦ replace σ f ⟧ ρ
      proof ρ = trans (replace-sound σ ρ (τ ρ) (λ _ → refl) e)
        (trans (same (τ ρ) (covered ρ)) (sym (replace-sound σ ρ (τ ρ) (λ _ → refl) f)))

    complete : ∀ x e f → OnBoundary x e f → both x e f ≡ true
    complete x e f same rewrite at-complete x i0 e f (λ _ → refl) same
                              | at-complete x i1 e f (λ _ → refl) same = refl

    -- Both faces matter, and other coordinates must stay free.
    _ : both 0 (atom 0) i0 ≡ false
    _ = refl

    _ : both 0 (atom 0) i1 ≡ false
    _ = refl

    _ : both 1 (atom 0 ∧ (atom 1 ∨ ~ atom 1)) (atom 0) ≡ true
    _ = refl

    _ : both 1 (atom 0 ∨ ~ atom 0) i1 ≡ false
    _ = refl

    -- In [?p x @ i = r x @ i], [x] is the newest binder, but [i] is
    -- the last argument. In the interval fragment, exchanging these
    -- slots must preserve the generic value as well as each face.
    module PointBeforeArgument where
      swap : ℕ → ℕ
      swap zero = 1
      swap (suc zero) = 0
      swap (suc (suc k)) = suc (suc k)

      exchange : I → I
      exchange = replace (λ k → atom (swap k))

      replay : ∀ e ρ → ⟦ exchange e ⟧ (λ k → ρ (swap k)) ≡ ⟦ e ⟧ ρ
      replay e ρ = replace-sound (λ k → atom (swap k)) (λ k → ρ (swap k)) ρ twice e
        where
        twice : ∀ k → ρ (swap (swap k)) ≡ ρ k
        twice zero = refl
        twice (suc zero) = refl
        twice (suc (suc k)) = refl

      face : ∀ v e f → at 0 v (exchange e) (exchange f) ≡ true →
             ∀ ρ → ⟦ v ⟧ (λ k → ρ (swap k)) ≡ ρ 1 → ⟦ e ⟧ ρ ≡ ⟦ f ⟧ ρ
      face v e f ok ρ eq = trans (sym (replay e ρ))
        (trans (at-sound 0 v (exchange e) (exchange f) ok (λ k → ρ (swap k)) eq)
               (replay f ρ))

    -- The image of a glued section must still be compared generically.
    boundary-only : Σ (both 0 (atom 0 ∨ ~ atom 0) i1 ≡ true)
                      (λ _ → convertible (atom 0 ∨ ~ atom 0) i1 ≡ false)
    boundary-only = refl , refl

------------------------------------------------------------------------
-- Comparing a stuck application spine by spine

-- `unify.ml` meets `f ā ?m`, waiting for ?m, against `f ā w`, stuck for
-- good on a neutral w. Comparing the spines solves ?m := w. That is the
-- only solution when no clause of f, with the fixed arguments ā
-- substituted, can return an application of f itself (`use_injectivity`,
-- as upstream's `canReduceToSelf`). Otherwise another
-- argument can reduce to the same stuck application, and committing to w
-- loses that solution.
--
-- The model has one function f on natural numbers with a clause for zero
-- and one for suc. `Val` holds normal forms: numerals, variables, and
-- stuck calls of f on a neutral argument. The fixed arguments are folded
-- into the clause bodies `on-zero` and `on-suc`. `forced-iff` proves that
-- every solution of `apply ?m ≡ call w` is w exactly when neither body can
-- be `call w`. `spine-solves` shows that w is a solution. `Recursive`
-- gives the counterexample `g zero = zero`, `g (suc n) = g n`: g (suc x)
-- and g x are the same stuck call, though suc x and x differ.
--
-- The model omits further arguments that are not fixed, other heads,
-- clauses that match deeper, and how definitional equality is decided. It
-- is a specification proof, not a proof about `unify.ml`.
module StuckSpines where
  data Empty : Set where

  absurd : {A : Set} → Empty → A
  absurd ()

  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  data Val : Set where
    zero′ : Val
    suc′ : Val → Val
    var : ℕ → Val
    call : Val → Val

  data Neutral : Val → Set where
    var : ∀ n → Neutral (var n)
    call : ∀ {v} → Neutral v → Neutral (call v)

  -- A numeral is never neutral.
  zero-neutral : ∀ {w} → zero′ ≡ w → Neutral w → Empty
  zero-neutral refl ()

  suc-neutral : ∀ {v w} → suc′ v ≡ w → Neutral w → Empty
  suc-neutral refl ()

  module Clauses (on-zero : Val) (on-suc : Val → Val) where
    apply : Val → Val
    apply zero′ = on-zero
    apply (suc′ v) = on-suc v
    apply (var n) = call (var n)
    apply (call v) = call (call v)

    -- No clause body is the stuck call `call w`.
    Avoids : Val → Set
    Avoids w = ((on-zero ≡ call w) → Empty) × (∀ v → on-suc v ≡ call w → Empty)

    spine-solves : ∀ {w} → Neutral w → apply w ≡ call w
    spine-solves (var n) = refl
    spine-solves (call n) = refl

    spine-forced : ∀ {w} → Avoids w → ∀ v → apply v ≡ call w → v ≡ w
    spine-forced (z , s) zero′ e = absurd (z e)
    spine-forced (z , s) (suc′ v) e = absurd (s v e)
    spine-forced _ (var n) refl = refl
    spine-forced _ (call v) refl = refl

    -- When a body can be the stuck call, that clause gives a second
    -- solution.
    forced-avoids : ∀ {w} → Neutral w → (∀ v → apply v ≡ call w → v ≡ w) → Avoids w
    forced-avoids n forced =
      (λ e → zero-neutral (forced zero′ e) n) , (λ v e → suc-neutral (forced (suc′ v) e) n)

    forced-iff : ∀ {w} → Neutral w →
      ((∀ v → apply v ≡ call w → v ≡ w) → Avoids w) × (Avoids w → ∀ v → apply v ≡ call w → v ≡ w)
    forced-iff n = forced-avoids n , spine-forced

  -- A constructor-headed f avoids every stuck call.
  module Headed where
    open Clauses zero′ suc′ using (Avoids)

    headed : ∀ w → Avoids w
    headed w = (λ ()) , (λ v ())

  -- `g zero = zero` and `g (suc n) = g n`: the suc clause returns a call
  -- of g, so ?m := x loses the solution suc x of `g ?m ≡ g x`.
  module Recursive where
    g : Val → Val
    g zero′ = zero′
    g (suc′ v) = g v
    g (var n) = call (var n)
    g (call v) = call (call v)

    open Clauses zero′ g using (apply)

    same-call : apply (suc′ (var 0)) ≡ apply (var 0)
    same-call = refl

    distinct : suc′ (var 0) ≡ var 0 → Empty
    distinct ()

    not-forced : (∀ v → apply v ≡ call (var 0) → v ≡ var 0) → Empty
    not-forced forced = distinct (forced (suc′ (var 0)) refl)

-- Solving `f ?x ≟ v` by inverting the clauses of f. Each clause records
-- the head its body always has, or `nothing` for an unknown head. The
-- candidates for a head h are the clauses with head h and the clauses
-- with an unknown head. Agda 2.8.0 reports an error for no candidate,
-- commits to a single candidate, and postpones otherwise.
module Injectivity where
  data Empty : Set where

  data Dec (P : Set) : Set where
    yes : P → Dec P
    no : (P → Empty) → Dec P

  data _⊎_ (A B : Set) : Set where
    inl : A → A ⊎ B
    inr : B → A ⊎ B

  record Clause (A V H : Set) : Set where
    field
      matches : A → Bool
      body : A → V
      known : Maybe H

  open Clause public using (matches; body; known)

  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  data All {C : Set} (P : C → Set) : List C → Set where
    [] : All P []
    _∷_ : ∀ {c cs} → P c → All P cs → All P (c ∷ cs)

  data _∈_ (i : ℕ) : List ℕ → Set where
    here : ∀ {is} → i ∈ (i ∷ is)
    there : ∀ {j is} → i ∈ is → i ∈ (j ∷ is)

  shift : List ℕ → List ℕ
  shift [] = []
  shift (i ∷ is) = suc i ∷ shift is

  shift-∈ : ∀ {i is} → i ∈ is → suc i ∈ shift is
  shift-∈ here = here
  shift-∈ (there p) = there (shift-∈ p)

  module Inversion {A V H : Set} (head : V → H) (decide : (x y : H) → Dec (x ≡ y)) where
    -- The recorded head is the head of every result of the clause.
    Valid : Clause A V H → Set
    Valid c = ∀ {h} x → matches c x ≡ true → known c ≡ just h → head (body c x) ≡ h

    -- Clause i is the first clause that matches x, and returns v.
    data Fires : List (Clause A V H) → A → ℕ → V → Set where
      here : ∀ {c cs x v} → matches c x ≡ true → body c x ≡ v → Fires (c ∷ cs) x zero v
      there : ∀ {c cs x i v} → matches c x ≡ false → Fires cs x i v → Fires (c ∷ cs) x (suc i) v

    step : Maybe H → H → List ℕ → List ℕ
    step nothing h rest = zero ∷ shift rest
    step (just k) h rest with decide k h
    ... | yes _ = zero ∷ shift rest
    ... | no _ = shift rest

    candidates : H → List (Clause A V H) → List ℕ
    candidates h [] = []
    candidates h (c ∷ cs) = step (known c) h (candidates h cs)

    absurd : ∀ {B : Set} → Empty → B
    absurd ()

    flip : ∀ {B : Set} {x y : B} → x ≡ y → y ≡ x
    flip refl = refl

    -- A clause whose result has head h is a candidate for h.
    step-fired : ∀ m {h rest} → (∀ {k} → m ≡ just k → h ≡ k) → zero ∈ step m h rest
    step-fired nothing _ = here
    step-fired (just k) {h} same with decide k h
    ... | yes _ = here
    ... | no different = absurd (different (flip (same refl)))

    step-later : ∀ m {h i rest} → i ∈ rest → suc i ∈ step m h rest
    step-later nothing p = there (shift-∈ p)
    step-later (just k) {h} p with decide k h
    ... | yes _ = there (shift-∈ p)
    ... | no _ = shift-∈ p

    -- The clause that fires is a candidate for the head of its result.
    fired-candidate : ∀ {cs x i v} → All Valid cs → Fires cs x i v → i ∈ candidates (head v) cs
    fired-candidate {c ∷ _} {x} (valid ∷ _) (here m refl) = step-fired (known c) (valid x m)
    fired-candidate {c ∷ _} (_ ∷ valid) (there _ f) = step-later (known c) (fired-candidate valid f)

    -- No candidate: the equation has no solution, so an error is sound.
    none : ∀ {cs x i v} → All Valid cs → candidates (head v) cs ≡ [] → Fires cs x i v → Empty
    none valid empty f = absent empty (fired-candidate valid f)
      where
        absent : ∀ {is i} → is ≡ [] → i ∈ is → Empty
        absent refl ()

    -- One candidate: every solution fires it, so committing loses nothing.
    commit : ∀ {cs x i j v} → All Valid cs → candidates (head v) cs ≡ j ∷ [] → Fires cs x i v → i ≡ j
    commit valid single f = only single (fired-candidate valid f)
      where
        only : ∀ {is i j} → is ≡ j ∷ [] → i ∈ is → i ≡ j
        only refl here = refl
        only refl (there ())

    -- Distinct recorded heads: every clause has a known head that no
    -- later clause shares.
    Avoids : H → Clause A V H → Set
    Avoids h c = Σ H (λ k → Σ (known c ≡ just k) (λ _ → k ≡ h → Empty))

    data Distinct : List (Clause A V H) → Set where
      [] : Distinct []
      cons : ∀ {c cs k} → known c ≡ just k → All (Avoids k) cs → Distinct cs → Distinct (c ∷ cs)

    shift-[] : ∀ {is} → is ≡ [] → shift is ≡ []
    shift-[] refl = refl

    avoided : ∀ {h cs} → All (Avoids h) cs → candidates h cs ≡ []
    avoided [] = refl
    avoided {h} {c ∷ cs} ((k , recorded , different) ∷ rest) = go (known c) recorded
      where
        go : ∀ m → m ≡ just k → step m h (candidates h cs) ≡ []
        go (just .k) refl with decide k h
        ... | yes same = absurd (different same)
        ... | no _ = shift-[] (avoided rest)

    At-most-one : List ℕ → Set
    At-most-one is = (is ≡ []) ⊎ Σ ℕ (λ j → is ≡ j ∷ [])

    shift-one : ∀ {is} → At-most-one is → At-most-one (shift is)
    shift-one (inl refl) = inl refl
    shift-one (inr (j , refl)) = inr (suc j , refl)

    -- With distinct heads, inversion never postpones: it either reports
    -- an error or commits to one clause.
    distinct-decides : ∀ {cs} h → Distinct cs → At-most-one (candidates h cs)
    distinct-decides h [] = inl refl
    distinct-decides h (cons {c} {cs} {k} recorded later rest) = go (known c) recorded
      where
        go : ∀ m → m ≡ just k → At-most-one (step m h (candidates h cs))
        go (just .k) refl with decide k h
        ... | yes refl = inr (zero , shift-zero (avoided later))
          where
            shift-zero : ∀ {is : List ℕ} → is ≡ [] → zero ∷ shift is ≡ zero ∷ []
            shift-zero refl = refl
        ... | no _ = shift-one (distinct-decides h rest)

    -- A clause whose body is injective on the arguments it matches.
    Injective : Clause A V H → Set
    Injective c = ∀ x y → matches c x ≡ true → matches c y ≡ true → body c x ≡ body c y → x ≡ y

    same-clause : ∀ {cs x y i v} → All Injective cs → Fires cs x i v → Fires cs y i v → x ≡ y
    same-clause {x = x} {y} (inj ∷ _) (here mx refl) (here my same) = inj x y mx my (flip same)
    same-clause (_ ∷ inj) (there _ fx) (there _ fy) = same-clause inj fx fy

    -- Distinct heads and injective bodies: the committed clause has a
    -- unique solution, so inversion finds the only one.
    unique : ∀ {cs x y i j v} → All Valid cs → Distinct cs → All Injective cs →
      Fires cs x i v → Fires cs y j v → x ≡ y
    unique {cs} {v = v} valid distinct inj fx fy with distinct-decides (head v) distinct
    ... | inl empty = absurd (none valid empty fx)
    ... | inr (k , single) = same-clause inj fx (align (commit valid single fx) (commit valid single fy) fy)
      where
        align : ∀ {i j k y} → i ≡ k → j ≡ k → Fires cs y j v → Fires cs y i v
        align refl refl f = f

  -- Concrete clauses over ℕ with results in a three-element type.
  module Examples where
    data Three : Set where
      a b c : Three

    decide-three : (x y : Three) → Dec (x ≡ y)
    decide-three a a = yes refl
    decide-three a b = no (λ ())
    decide-three a c = no (λ ())
    decide-three b a = no (λ ())
    decide-three b b = yes refl
    decide-three b c = no (λ ())
    decide-three c a = no (λ ())
    decide-three c b = no (λ ())
    decide-three c c = yes refl

    id : Three → Three
    id x = x

    open Inversion {ℕ} {Three} {Three} id decide-three using (Fires; here; there; candidates)

    is-zero is-suc : ℕ → Bool
    is-zero zero = true
    is-zero (suc _) = false
    is-suc zero = false
    is-suc (suc _) = true

    returns : Maybe Three → Three → Clause ℕ Three Three
    returns h r = record { matches = λ _ → true ; body = λ _ → r ; known = h }

    on-zero : Maybe Three → Three → Clause ℕ Three Three
    on-zero h r = record { matches = is-zero ; body = λ _ → r ; known = h }

    -- f zero = a; f (suc n) = b. Heads are distinct, so `f ?x ≟ a`
    -- commits to the first clause and ?x := zero.
    f : List (Clause ℕ Three Three)
    f = on-zero (just a) a ∷ returns (just b) b ∷ []

    f-solved : ∀ {x i} → Fires f x i a → x ≡ zero
    f-solved (here {x = zero} _ _) = refl
    f-solved (here {x = suc _} () _)
    f-solved (there _ (here _ ()))
    f-solved (there _ (there _ ()))

    -- g zero = a; g (suc n) = a. Both clauses are candidates for a, and
    -- each has a solution, so committing to either loses the other.
    g : List (Clause ℕ Three Three)
    g = on-zero (just a) a ∷ returns (just a) a ∷ []

    g-two : Fires g zero zero a × Fires g (suc zero) (suc zero) a
    g-two = here refl refl , there refl (here refl refl)

    -- h zero = a; h (suc n) = k n with k n = a. The second head is
    -- unknown. Only the first clause records head a, yet the second
    -- clause also solves `h ?x ≟ a`: unknown heads must be candidates.
    h : List (Clause ℕ Three Three)
    h = on-zero (just a) a ∷ returns nothing a ∷ []

    h-candidates : candidates a h ≡ zero ∷ suc zero ∷ []
    h-candidates = refl

    h-second : Fires h (suc zero) (suc zero) a
    h-second = there refl (here refl refl)

-- Size constraints of `--sized-types`, read in ℕ extended with ∞, where
-- ↑ ∞ = ∞. A constraint relates two size terms, each a variable or ∞
-- with a number of successors added. The model shows why a positive
-- cycle forces ∞, and why ∞ < ∞ breaks the well-foundedness that
-- termination by size decrease relies on.
module SizeConstraints where
  data Empty : Set where

  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  data Size : Set where
    fin : ℕ → Size
    ∞ : Size

  -- n applications of ↑
  ups : Size → ℕ → Size
  ups (fin m) n = fin (n + m)
  ups ∞ _ = ∞

  data _≤ℕ_ : ℕ → ℕ → Set where
    z≤n : ∀ {n} → zero ≤ℕ n
    s≤s : ∀ {m n} → m ≤ℕ n → suc m ≤ℕ suc n

  data _≤_ : Size → Size → Set where
    fin≤fin : ∀ {m n} → m ≤ℕ n → fin m ≤ fin n
    ≤∞ : ∀ {a} → a ≤ ∞

  _<_ : Size → Size → Set
  a < b = ups a 1 ≤ b

  -- Agda 2.8.0 accepts ∞ : Size< ∞. The model agrees.
  ∞<∞ : ∞ < ∞
  ∞<∞ = ≤∞

  data Acc (a : Size) : Set where
    acc : (∀ b → b < a → Acc b) → Acc a

  -- No descending argument can end at ∞, so ∞ is not accessible.
  ∞-inaccessible : Acc ∞ → Empty
  ∞-inaccessible (acc below) = ∞-inaccessible (below ∞ ∞<∞)

  ≤ℕ-trans : ∀ {a b c} → a ≤ℕ b → b ≤ℕ c → a ≤ℕ c
  ≤ℕ-trans z≤n _ = z≤n
  ≤ℕ-trans (s≤s p) (s≤s q) = s≤s (≤ℕ-trans p q)

  weaken : ∀ {c m n} → c < fin m → m ≤ℕ n → c < fin n
  weaken {fin _} (fin≤fin q) p = fin≤fin (≤ℕ-trans q p)

  -- Below a finite bound, every size is finite and accessible.
  below : ∀ n b → b < fin n → Acc b
  below zero (fin _) (fin≤fin ())
  below (suc n) (fin m) (fin≤fin (s≤s p)) = acc (λ c q → below n c (weaken q p))

  finite-accessible : ∀ n → Acc (fin n)
  finite-accessible n = acc (below n)

  -- A size term ↑ⁿ x for a variable x, or ∞.
  data Term : Set where
    var : ℕ → ℕ → Term
    inf : Term

  value : (ℕ → Size) → Term → Size
  value ρ (var x n) = ups (ρ x) n
  value ρ inf = ∞

  -- lower ≤ upper
  record Constraint : Set where
    constructor _≼_
    field
      lower upper : Term

  Holds : (ℕ → Size) → Constraint → Set
  Holds ρ (a ≼ b) = value ρ a ≤ value ρ b

  data All (ρ : ℕ → Size) : List Constraint → Set where
    [] : All ρ []
    _∷_ : ∀ {c cs} → Holds ρ c → All ρ cs → All ρ (c ∷ cs)

  -- The solver may accept a constraint under hypotheses, such as the
  -- bounds of `i : Size< j` in the context, only when every assignment
  -- that satisfies the hypotheses satisfies it.
  Entails : List Constraint → Constraint → Set
  Entails hyps c = ∀ ρ → All ρ hyps → Holds ρ c

  ≤ℕ-step : ∀ {m n} → m ≤ℕ n → m ≤ℕ suc n
  ≤ℕ-step z≤n = z≤n
  ≤ℕ-step (s≤s p) = s≤s (≤ℕ-step p)

  -- From i < j, accept i ≤ j: Size< j is a subtype of Size.
  i<j⇒i≤j : Entails (var 0 1 ≼ var 1 0 ∷ []) (var 0 0 ≼ var 1 0)
  i<j⇒i≤j ρ (h ∷ []) = go (ρ 0) (ρ 1) h
    where
      go : ∀ a b → ups a 1 ≤ ups b 0 → ups a 0 ≤ ups b 0
      go _ ∞ _ = ≤∞
      go (fin _) (fin _) (fin≤fin (s≤s p)) = fin≤fin (≤ℕ-step p)
      go ∞ (fin _) ()

  -- From i < j, reject j ≤ i: i = 0, j = 1 satisfies the hypothesis.
  sample : ℕ → Size
  sample zero = fin 0
  sample (suc _) = fin 1

  j≤i-rejected : Entails (var 0 1 ≼ var 1 0 ∷ []) (var 1 0 ≼ var 0 0) → Empty
  j≤i-rejected entails with entails sample (fin≤fin (s≤s z≤n) ∷ [])
  ... | fin≤fin ()

  -- A cycle that adds a successor has no finite solution: x + 1 ≤ y and
  -- y ≤ x force both to ∞. A solver must assign ∞ there, and ∞ is the
  -- size at which descent is not well-founded.
  cycle-infinite : ∀ ρ → All ρ (var 0 1 ≼ var 1 0 ∷ var 1 0 ≼ var 0 0 ∷ []) →
    (ρ 0 ≡ ∞) × (ρ 1 ≡ ∞)
  cycle-infinite ρ (up ∷ down ∷ []) = go (ρ 0) (ρ 1) up down
    where
      no-shrink : ∀ {m n} → suc m ≤ℕ n → n ≤ℕ m → Empty
      no-shrink (s≤s p) (s≤s q) = no-shrink p q

      go : ∀ a b → ups a 1 ≤ ups b 0 → ups b 0 ≤ ups a 0 → (a ≡ ∞) × (b ≡ ∞)
      go ∞ ∞ _ _ = refl , refl
      go (fin m) (fin n) (fin≤fin p) (fin≤fin q) with no-shrink p q
      ... | ()
      go (fin _) ∞ _ ()
      go ∞ (fin _) () _

  -- Both ∞ satisfy it.
  cycle-solved : All (λ _ → ∞) (var 0 1 ≼ var 1 0 ∷ var 1 0 ≼ var 0 0 ∷ [])
  cycle-solved = ≤∞ ∷ ≤∞ ∷ []

  -- Termination by a size bound. A plain argument `j : Size< i` may be ∞
  -- when `i` is, so the bound alone allows a call chain that never ends:
  -- every step of the constant chain at ∞ descends.
  forever : ℕ → Size
  forever _ = ∞

  descends-forever : ∀ n → forever (suc n) < forever n
  descends-forever n = ∞<∞

  -- A size that a constructor pattern binds names a subterm instead. A
  -- sized natural number at ↑ i has its predecessor at i, with ↑ ∞ = ∞ as
  -- in Agda, so there are values at ∞ with predecessors at ∞.
  data SNat : Size → Set where
    zero : ∀ {i} → SNat (ups i 1)
    suc : ∀ {i} → SNat i → SNat (ups i 1)

  record Sized : Set where
    constructor sized
    field
      size : Size
      number : SNat size

  -- The immediate subterm order: the field of a `suc` pattern.
  _⊏_ : Sized → Sized → Set
  smaller ⊏ sized _ zero = Empty
  smaller ⊏ sized _ (suc {i} n) = smaller ≡ sized i n

  data Reachable (v : Sized) : Set where
    reach : (∀ w → w ⊏ v → Reachable w) → Reachable v

  -- Every value, at every size including ∞, is accessible for the subterm
  -- order, so a call that passes a constructor's field descends in a
  -- well-founded order even where the sizes do not.
  values-accessible : ∀ {s} (n : SNat s) → Reachable (sized s n)
  values-accessible zero = reach (λ _ ())
  values-accessible (suc n) = reach λ { _ refl → values-accessible n }

  -- A value at ∞ whose predecessor is also at ∞: the size does not
  -- decrease, and the value still is accessible.
  one-at-∞ : SNat ∞
  one-at-∞ = suc {∞} (zero {∞})

  one-at-∞-reachable : Reachable (sized ∞ one-at-∞)
  one-at-∞-reachable = values-accessible one-at-∞

-- A local opaque signature may refer to an index that the enclosing
-- definition will solve. Its own hole must be solved at the signature.
-- Model the two assignment attempts for distinct flexible heads. A failed
-- attempt leaves the other direction available. The result names the
-- surviving head, or nothing when control passes to the pruning rules.
module SealedIndices where
  open import Agda.Builtin.Nat using (_<_)

  not : Bool → Bool
  not true = false
  not false = true

  _∧_ _∨_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ _ = false
  true ∨ _ = true
  false ∨ b = b

  data Meta : Set where
    meta : (birth : ℕ) (kept : Bool) → Meta

  right-first : ℕ → Meta → Meta → Bool
  right-first mark (meta x k) (meta y l) =
    (k ∧ (not l ∨ (x < y))) ∨
    ((x < mark) ∧ (not (y < mark) ∧ not l))

  attempt : (try-right : Bool) (x y : ℕ) (can-assign-x can-assign-y : Bool) →
            Maybe ℕ
  attempt true  x y _     true  = just x
  attempt true  x y true  false = just y
  attempt true  x y false false = nothing
  attempt false x y true  _     = just y
  attempt false x y false true  = just x
  attempt false x y false false = nothing

  survivor : ℕ → Meta → Meta → Bool → Bool → Maybe ℕ
  survivor mark (meta x k) (meta y l) =
    attempt (right-first mark (meta x k) (meta y l)) x y

  -- If the signature's unkept hole can be assigned, the enclosing unknown
  -- survives in both orientations, whether or not that unknown is kept.
  outer-left : ∀ mark x y k ok → (x < mark) ≡ true → (y < mark) ≡ false →
    survivor mark (meta x k) (meta y false) ok true ≡ just x
  outer-left mark x y true ok before after = refl
  outer-left mark x y false ok before after rewrite before | after = refl

  outer-right : ∀ mark x y k ok → (x < mark) ≡ true → (y < mark) ≡ false →
    survivor mark (meta y false) (meta x k) true ok ≡ just x
  outer-right mark x y k ok before after rewrite after = refl

  never-right : ∀ a b → (a ∧ (not b ∧ false)) ≡ false
  never-right false b = refl
  never-right true true = refl
  never-right true false = refl

  -- A kept local head takes priority even across the signature boundary.
  keep-left : ∀ mark x y ok →
    survivor mark (meta x true) (meta y false) ok true ≡ just x
  keep-left mark x y ok = refl

  keep-right : ∀ mark x y ok →
    survivor mark (meta x false) (meta y true) true ok ≡ just y
  keep-right mark x y ok rewrite never-right (x < mark) (y < mark) = refl

  -- When both are kept, the older head wins.
  older-left : ∀ mark x y ok → (x < y) ≡ true →
    survivor mark (meta x true) (meta y true) ok true ≡ just x
  older-left mark x y ok older rewrite older = refl

  older-right : ∀ mark x y ok → (x < y) ≡ false →
    survivor mark (meta x true) (meta y true) true ok ≡ just y
  older-right mark x y ok newer
    rewrite newer | never-right (x < mark) (y < mark) = refl

  at-zero : ∀ x → (x < 0) ≡ false
  at-zero zero = refl
  at-zero (suc n) = refl

  -- Inside either scope, orientation agrees with a check without a mark.
  same-scope : ∀ mark x y k l → (x < mark) ≡ (y < mark) →
    right-first mark (meta x k) (meta y l) ≡ right-first 0 (meta x k) (meta y l)
  same-scope mark x y k l same rewrite same | at-zero x with y < mark
  ... | true = refl
  ... | false = refl

  -- No preference can change the outcome when at most one direction
  -- passes the scope and assignment checks.
  only-left : ∀ first x y → attempt first x y true false ≡ just y
  only-left true x y = refl
  only-left false x y = refl

  only-right : ∀ first x y → attempt first x y false true ≡ just x
  only-right true x y = refl
  only-right false x y = refl

  neither : ∀ first x y → attempt first x y false false ≡ nothing
  neither true x y = refl
  neither false x y = refl

-- Here c's implicit index is unknown while the opaque type is checked.
-- Checking the enclosing result eventually fixes it to the chosen index.
module OpaqueIndex (F : ℕ → Set) (make : {n : ℕ} → ℕ → F n)
                   (T : (n : ℕ) → F n → Set)
                   (witness : {n : ℕ} (x : F n) → T n x)
                   (use : {n : ℕ} (x : F n) → T n x → F n) where
  through-signature : (n : ℕ) → F n
  through-signature n = use c f
    where
    c = make 1
    opaque
      f : T _ c
      f = witness c
