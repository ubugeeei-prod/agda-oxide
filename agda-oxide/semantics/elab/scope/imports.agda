{-# OPTIONS --safe --without-K #-}

module imports where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Opening a module brings its names into scope, filtered by directives:
-- `using` keeps only the listed names (only), `hiding` removes the listed
-- names (without).

infix 4 _∈ᵇ_

_∈ᵇ_ : ℕ → List ℕ → Bool
x ∈ᵇ [] = false
x ∈ᵇ (y ∷ ys) with x == y
... | true = true
... | false = x ∈ᵇ ys

not : Bool → Bool
not true = false
not false = true

filter : (ℕ → Bool) → List ℕ → List ℕ
filter p [] = []
filter p (x ∷ xs) with p x
... | true = x ∷ filter p xs
... | false = filter p xs

only : List ℕ → List ℕ → List ℕ
only names exported = filter (λ x → x ∈ᵇ names) exported

without : List ℕ → List ℕ → List ℕ
without names exported = filter (λ x → not (x ∈ᵇ names)) exported

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero r = refl
==-sound (suc m) (suc n) r rewrite ==-sound m n r = refl

-- A name that passes the filter satisfies it.
filter-sound : ∀ p x xs → (x ∈ᵇ filter p xs) ≡ true → p x ≡ true
filter-sound p x (y ∷ ys) q with p y in holds
filter-sound p x (y ∷ ys) q | true with x == y in same
filter-sound p x (y ∷ ys) q | true | true rewrite ==-sound x y same = holds
filter-sound p x (y ∷ ys) q | true | false = filter-sound p x ys q
filter-sound p x (y ∷ ys) q | false = filter-sound p x ys q

-- Only listed names are opened by `using` …
only-listed : ∀ names exported x →
  (x ∈ᵇ only names exported) ≡ true → (x ∈ᵇ names) ≡ true
only-listed names exported x q = filter-sound (λ y → y ∈ᵇ names) x exported q

not-true : ∀ b → not b ≡ true → b ≡ false
not-true false p = refl

-- … and a hidden name is never opened.
without-removes : ∀ names exported x →
  (x ∈ᵇ without names exported) ≡ true → (x ∈ᵇ names) ≡ false
without-removes names exported x q =
  not-true (x ∈ᵇ names) (filter-sound (λ y → not (y ∈ᵇ names)) x exported q)

-- Opening everything changes nothing; opening nothing opens nothing.
without-nothing : ∀ exported → without [] exported ≡ exported
without-nothing [] = refl
without-nothing (x ∷ xs) rewrite without-nothing xs = refl

only-nothing : ∀ exported → only [] exported ≡ []
only-nothing [] = refl
only-nothing (x ∷ xs) = only-nothing xs

-- An opening may bring a name that already stands for something. The name
-- then stands for one definition, for constructors that share it, or for
-- several things, and a name that stands for several things cannot be used.
-- Definitions are told apart by a number. Fields, which also share a name,
-- are not modeled.

data Meaning : Set where
  one : ℕ → Meaning
  constructors : List ℕ → Meaning
  several : Meaning

infixr 5 _++_

_++_ : List ℕ → List ℕ → List ℕ
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

-- The constructors brought later come first; those already there follow,
-- each once.
merge : List ℕ → List ℕ → List ℕ
merge after before = after ++ without after before

overlay : Meaning → Meaning → Meaning
overlay (one a) (one b) with a == b
... | true = one b
... | false = several
overlay (constructors before) (constructors after) =
  constructors (merge after before)
overlay _ _ = several

==-refl : ∀ n → (n == n) ≡ true
==-refl zero = refl
==-refl (suc n) = ==-refl n

-- A definition reached a second way is itself.
overlay-same : ∀ a → overlay (one a) (one a) ≡ one a
overlay-same a rewrite ==-refl a = refl

-- Two definitions leave the name ambiguous.
overlay-different : ∀ a b → (a == b) ≡ false → overlay (one a) (one b) ≡ several
overlay-different a b p rewrite p = refl

-- An ambiguous name stays ambiguous, whatever is opened over it and
-- whatever it is opened over.
several-left : ∀ m → overlay several m ≡ several
several-left m = refl

several-right : ∀ m → overlay m several ≡ several
several-right (one a) = refl
several-right (constructors cs) = refl
several-right several = refl

opened : Meaning → List Meaning → Meaning
opened m [] = m
opened m (n ∷ ns) = opened (overlay m n) ns

several-stays : ∀ ms → opened several ms ≡ several
several-stays [] = refl
several-stays (m ∷ ms) = several-stays ms

-- Constructors stand side by side: none is lost, whichever opening brought it.
∈ᵇ-++ˡ : ∀ x xs ys → (x ∈ᵇ xs) ≡ true → (x ∈ᵇ (xs ++ ys)) ≡ true
∈ᵇ-++ˡ x (y ∷ xs) ys p with x == y
... | true = refl
... | false = ∈ᵇ-++ˡ x xs ys p

∈ᵇ-++ʳ : ∀ x xs ys → (x ∈ᵇ ys) ≡ true → (x ∈ᵇ (xs ++ ys)) ≡ true
∈ᵇ-++ʳ x [] ys p = p
∈ᵇ-++ʳ x (y ∷ xs) ys p with x == y
... | true = refl
... | false = ∈ᵇ-++ʳ x xs ys p

-- A name that satisfies the filter passes it.
filter-complete : ∀ p x xs → p x ≡ true → (x ∈ᵇ xs) ≡ true →
  (x ∈ᵇ filter p xs) ≡ true
filter-complete p x (y ∷ ys) holds q with x == y in same
filter-complete p x (y ∷ ys) holds q | true
  rewrite ==-sound x y same | holds | ==-refl y = refl
filter-complete p x (y ∷ ys) holds q | false with p y
... | true rewrite same = filter-complete p x ys holds q
... | false = filter-complete p x ys holds q

not-false : ∀ b → b ≡ false → not b ≡ true
not-false false refl = refl

merge-after : ∀ x after before →
  (x ∈ᵇ after) ≡ true → (x ∈ᵇ merge after before) ≡ true
merge-after x after before p = ∈ᵇ-++ˡ x after (without after before) p

merge-before′ : ∀ x after before b → (x ∈ᵇ after) ≡ b →
  (x ∈ᵇ before) ≡ true → (x ∈ᵇ merge after before) ≡ true
merge-before′ x after before true known p =
  ∈ᵇ-++ˡ x after (without after before) known
merge-before′ x after before false known p =
  ∈ᵇ-++ʳ x after (without after before)
    (filter-complete (λ y → not (y ∈ᵇ after)) x before
      (not-false (x ∈ᵇ after) known) p)

merge-before : ∀ x after before →
  (x ∈ᵇ before) ≡ true → (x ∈ᵇ merge after before) ≡ true
merge-before x after before = merge-before′ x after before (x ∈ᵇ after) refl

-- What a public opening brings becomes the module's own, so there two
-- meanings of one name must be compatible. What is admitted that way never
-- leaves an exported name ambiguous.
compatible : Meaning → Meaning → Bool
compatible (one a) (one b) = a == b
compatible (constructors _) (constructors _) = true
compatible _ _ = false

incompatible-several : ∀ m n → compatible m n ≡ false → overlay m n ≡ several
incompatible-several (one a) (one b) p rewrite p = refl
incompatible-several (one a) (constructors cs) p = refl
incompatible-several (one a) several p = refl
incompatible-several (constructors cs) (one b) p = refl
incompatible-several (constructors cs) several p = refl
incompatible-several several n p = refl

-- Renaming and module names are covered by the executable cases.

-- A single qualified spelling selects a constructor through its expected type.
module ConstructorExports where
  data Left : Set where
    pack : ℕ → Left

  data Right : Set where
    pack : Bool → Right

open ConstructorExports using (Left; Right; pack)

read-left : Left → ℕ
read-left (pack n) = n

read-right : Right → Bool
read-right (pack b) = b

exported-left : read-left (ConstructorExports.pack 3) ≡ 3
exported-left = refl

exported-right : read-right (ConstructorExports.pack true) ≡ true
exported-right = refl

-- The qualified view changes only for the same file and the still-bound path.
-- Booleans stand for the file-key and physical-view comparisons. The opening
-- directive is represented independently by 'only' above.
reopen : Bool → Bool → List ℕ → List ℕ → List ℕ
reopen true true selected exported = exported
reopen true false selected exported = selected
reopen false _ selected exported = selected

reopen-exported : ∀ selected exported →
  reopen true true selected exported ≡ exported
reopen-exported selected exported = refl

reopen-other-file : ∀ own selected exported →
  reopen false own selected exported ≡ selected
reopen-other-file own selected exported = refl

reopen-rebound : ∀ selected exported →
  reopen true false selected exported ≡ selected
reopen-rebound selected exported = refl

-- For unrenamed, compatible names, a plain import adds its selection
-- to the earlier qualified view. The opening filter still controls the
-- unqualified names independently.
qualified : List ℕ → List ℕ → List ℕ → List ℕ
qualified earlier requested exported = merge (only requested exported) earlier

qualified-retains : ∀ x earlier requested exported →
  (x ∈ᵇ earlier) ≡ true →
  (x ∈ᵇ qualified earlier requested exported) ≡ true
qualified-retains x earlier requested exported =
  merge-before x (only requested exported) earlier

qualified-adds : ∀ x earlier requested exported →
  (x ∈ᵇ requested) ≡ true → (x ∈ᵇ exported) ≡ true →
  (x ∈ᵇ qualified earlier requested exported) ≡ true
qualified-adds x earlier requested exported selected public-name =
  merge-after x (only requested exported) earlier
    (filter-complete (λ y → y ∈ᵇ requested) x exported selected public-name)

module RenamedFixity where
  open import Agda.Builtin.Nat using (_+_; _-_)

  module Arithmetic where
    infixr 5 _⊖_
    _⊖_ : ℕ → ℕ → ℕ
    _⊖_ = _-_

  open Arithmetic using (_⊖_)
  open Arithmetic using () renaming (_⊖_ to infixl 8.5 _⊘_)

  original : 9 ⊖ 4 ⊖ 2 ≡ 7
  original = refl

  renamed : 9 ⊘ 4 ⊘ 2 ≡ 3
  renamed = refl

  precedence : 12 ⊘ 7 + 1 ≡ 6
  precedence = refl

------------------------------------------------------------------------
-- --safe is coinfective

-- Agda rejects a module that uses --safe and imports a module that does
-- not (`CoInfectiveImport`). It checks only the direct imports of the
-- module being checked, yet the property wanted is transitive: nothing a
-- --safe module depends on, however indirectly, was checked without
-- --safe. This section proves on an import graph that the direct check
-- gives the transitive property when every module passes it, and that a
-- transitive violation is always caught at a direct import of some module
-- on the path. A decision procedure over a finite list of imports checks
-- each import once, without a reachability search.
--
-- The model records for each module only whether it uses --safe. It omits
-- the other coinfective and infective options, what --safe forbids inside
-- a module, and the interface files that carry the flag. agx does not
-- implement this check at this commit: it accepts a --safe module that
-- imports a module without --safe. This is a specification proof about
-- the model, not a proof about agx.
module SafeImports where
  data Empty : Set where

  record Σ (A : Set) (B : A → Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B fst

  infixr 4 _,_
  infixr 2 _×_

  _×_ : Set → Set → Set
  A × B = Σ A (λ _ → B)

  clash : ∀ {x : Bool} → x ≡ true → x ≡ false → Empty
  clash refl ()

  module Graph
    (Module : Set)
    (Imports : Module → Module → Set)
    (safe : Module → Bool) where

    data Reach : Module → Module → Set where
      here : ∀ {a} → Reach a a
      there : ∀ {a b c} → Imports a b → Reach b c → Reach a c

    -- Agda's check of one module: a --safe module imports only --safe
    -- modules.
    Direct : Set
    Direct = ∀ {a b} → Imports a b → safe a ≡ true → safe b ≡ true

    -- What --safe promises: every dependency was checked with --safe.
    Transitive : Set
    Transitive = ∀ {a b} → Reach a b → safe a ≡ true → safe b ≡ true

    direct-transitive : Direct → Transitive
    direct-transitive direct here s = s
    direct-transitive direct (there i r) s = direct-transitive direct r (direct i s)

    transitive-direct : Transitive → Direct
    transitive-direct transitive i s = transitive (there i here) s

    -- An import that the check rejects, reached from a.
    record Violation (a : Module) : Set where
      constructor violation
      field
        {importer imported} : Module
        reached : Reach a importer
        edge : Imports importer imported
        importer-safe : safe importer ≡ true
        imported-unsafe : safe imported ≡ false

    shift : ∀ {a m} → Imports a m → Violation m → Violation a
    shift i (violation r e s u) = violation (there i r) e s u

    blame-at : ∀ {a m} → Imports a m → safe a ≡ true →
      (x : Bool) → safe m ≡ x → (safe m ≡ true → Violation m) → Violation a
    blame-at i s true sm rest = shift i (rest sm)
    blame-at i s false sm _ = violation here i s sm

    -- A --safe module that depends on a module without --safe has a
    -- rejected import on the way there.
    blame : ∀ {a b} → Reach a b → safe a ≡ true → safe b ≡ false → Violation a
    blame here s u = absurd (clash s u)
      where
        absurd : {A : Set} → Empty → A
        absurd ()
    blame (there {b = m} i r) s u = blame-at i s (safe m) refl (λ sm → blame r sm u)

  -- Checking a finite program: every import is checked once.
  module Decide
    (Module : Set)
    (safe : Module → Bool)
    (imports : List (Module × Module)) where

    data _∈_ {A : Set} (x : A) : List A → Set where
      here : ∀ {xs} → x ∈ (x ∷ xs)
      there : ∀ {y xs} → x ∈ xs → x ∈ (y ∷ xs)

    Imports : Module → Module → Set
    Imports a b = (a , b) ∈ imports

    open Graph Module Imports safe using
      (Reach; here; there; Direct; Transitive; direct-transitive; violation; blame)

    infixr 6 _&&_
    infixr 5 _||_

    _&&_ : Bool → Bool → Bool
    true && b = b
    false && _ = false

    _||_ : Bool → Bool → Bool
    true || _ = true
    false || b = b

    any : {A : Set} → (A → Bool) → List A → Bool
    any f [] = false
    any f (x ∷ xs) = f x || any f xs

    data Either (A B : Set) : Set where
      left : A → Either A B
      right : B → Either A B

    ||-cases : ∀ {a b} → (a || b) ≡ true → Either (a ≡ true) (b ≡ true)
    ||-cases {true} _ = left refl
    ||-cases {false} p = right p

    ||-left : ∀ {a} b → a ≡ true → (a || b) ≡ true
    ||-left _ refl = refl

    ||-right : ∀ a {b} → b ≡ true → (a || b) ≡ true
    ||-right true _ = refl
    ||-right false p = p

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

    &&-left : ∀ {a b} → (a && b) ≡ true → a ≡ true
    &&-left {true} _ = refl
    &&-left {false} ()

    &&-right : ∀ {a b} → (a && b) ≡ true → b ≡ true
    &&-right {true} p = p
    &&-right {false} ()

    &&-intro : ∀ {a b} → a ≡ true → b ≡ true → (a && b) ≡ true
    &&-intro refl refl = refl

    -- The direct check of one import.
    violates : Module × Module → Bool
    violates (a , b) = safe a && not (safe b)

    rejects : Bool
    rejects = any violates imports

    -- A rejected import is itself a dependency of a --safe module on one
    -- without --safe.
    rejects-sound : rejects ≡ true →
      Σ Module (λ a → Σ Module (λ b → Reach a b × safe a ≡ true × safe b ≡ false))
    rejects-sound p with any-true violates imports p
    ... | (a , b) , m , v =
      a , b , there m here , &&-left v , not-true (safe b) (&&-right {safe a} v)

    -- Every such dependency, however indirect, is rejected.
    rejects-complete : ∀ {a b} → Reach a b → safe a ≡ true → safe b ≡ false →
      rejects ≡ true
    rejects-complete r s u with blame r s u
    ... | violation {x} {y} _ e sx uy =
      any-intro violates e (&&-intro sx (not-false (safe y) uy))

    -- A program whose imports are all accepted keeps the --safe promise.
    accepted-transitive : rejects ≡ false → Transitive
    accepted-transitive p = direct-transitive direct
      where
        absurd : {A : Set} → Empty → A
        absurd ()

        decide : ∀ {a b} → Imports a b → safe a ≡ true →
          (x : Bool) → safe b ≡ x → safe b ≡ true
        decide i s true q = q
        decide i s false q = absurd (clash (rejects-complete (there i here) s q) p)

        direct : Direct
        direct {a} {b} i s = decide i s (safe b) refl

  -- The probe: safe_top uses --safe and imports middle, which imports
  -- unsafe_dep, which postulates. Agda rejects `open import middle` in
  -- safe_top. If middle used --safe, Agda would reject middle's import.
  module Probe where
    data Name : Set where
      safe-top middle unsafe-dep : Name

    graph : List (Name × Name)
    graph = (safe-top , middle) ∷ (middle , unsafe-dep) ∷ []

    as-written : Name → Bool
    as-written safe-top = true
    as-written middle = false
    as-written unsafe-dep = false

    safe-middle : Name → Bool
    safe-middle safe-top = true
    safe-middle middle = true
    safe-middle unsafe-dep = false

    all-safe : Name → Bool
    all-safe _ = true

    _ : Decide.rejects Name as-written graph ≡ true
    _ = refl

    _ : Decide.rejects Name safe-middle graph ≡ true
    _ = refl

    _ : Decide.rejects Name all-safe graph ≡ false
    _ = refl
