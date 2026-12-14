{-# OPTIONS --safe --without-K #-}

module clauses where

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤)

module RepeatedAfterRefinement where
  forced : ∀ m n → m ≡ zero → n ≡ zero → ℕ
  forced x x refl refl = x

  forced-β : forced zero zero refl refl ≡ zero
  forced-β = refl

  record One : Set where
    constructor star

  same : One → One → One
  same x x = x

  same-β : (x y : One) → same x y ≡ star
  same-β x y = refl

module AliasedEvidence where
  data Empty : Set where

  Positive : ℕ → Set
  Positive zero = Empty
  Positive (suc _) = ⊤

  record NonZero (n : ℕ) : Set where
    field positive : Positive n

  record Multiple (m n : ℕ) : Set where
    constructor multiple
    field
      factor : ℕ
      equation : n ≡ factor * m

  -- A zero factor would force n to zero through the equation field.
  preceding-factor : ∀ {n m} → .{{_ : NonZero n}} → Multiple m n → ℕ
  preceding-factor {.(suc q * m)} {m} (multiple (suc q) refl) = q

  factor-value : preceding-factor {6} {2} {{record {}}} (multiple 3 refl) ≡ 2
  factor-value = refl

record Pair : Set where
  constructor pair
  field first second : ℕ

using-pair : ℕ → ℕ
using-pair n using pair x y ← pair n (suc zero) | total ← x + y = total

using-pair-β : using-pair (suc zero) ≡ suc (suc zero)
using-pair-β = refl

data At : ℕ → Set where
  at : (k : ℕ) → At k

forced-name : ∀ {k} → At k → At k → ℕ
forced-name (at k) (at k) = k

forced-name-β : forced-name (at zero) (at zero) ≡ zero
forced-name-β = refl

module TrailingArguments where
  combine : ℕ → ℕ → ℕ
  combine x zero = x
  combine = λ x y → x + (y + y)

  -- Both arguments reach the shorter clause in telescope order.
  combine-β : combine 3 4 ≡ 11
  combine-β = refl

  certify : (n m : ℕ) → m ≡ m
  certify n zero = refl
  certify n = λ m → refl

  certify-β : certify 3 4 ≡ refl
  certify-β = refl

private
  variable
    A : Set

-- A case tree addresses the arguments and constructor fields it has bound by
-- slot. The environment is a list with the newest slot first; a split puts a
-- constructor's fields in front of it.

infixr 5 _++_

_++_ : List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

size : List A → ℕ
size [] = 0
size (_ ∷ xs) = suc (size xs)

infix 5 _⟨_⟩

_⟨_⟩ : List A → ℕ → Maybe A
[] ⟨ i ⟩ = nothing
(x ∷ xs) ⟨ zero ⟩ = just x
(x ∷ xs) ⟨ suc i ⟩ = xs ⟨ i ⟩

-- The fields of the matched constructor are found in front …
fields-first : ∀ (fs ρ : List A) i v → fs ⟨ i ⟩ ≡ just v → (fs ++ ρ) ⟨ i ⟩ ≡ just v
fields-first (f ∷ fs) ρ zero v p = p
fields-first (f ∷ fs) ρ (suc i) v p = fields-first fs ρ i v p

-- … and every slot bound earlier is where it was, shifted by their number:
-- a leaf's body can still name every variable bound on the way to it.
earlier-shifted : ∀ (fs ρ : List A) i → (fs ++ ρ) ⟨ size fs + i ⟩ ≡ ρ ⟨ i ⟩
earlier-shifted [] ρ i = refl
earlier-shifted (f ∷ fs) ρ i = earlier-shifted fs ρ i

-- A split grows the environment by the number of fields, so the slot numbers
-- assigned during elaboration are the ones the tree finds when it runs.
size-++ : ∀ (fs ρ : List A) → size (fs ++ ρ) ≡ size fs + size ρ
size-++ [] ρ = refl
size-++ (f ∷ fs) ρ rewrite size-++ fs ρ = refl

-- A constructor without fields leaves the environment as it was.
no-fields : ∀ (ρ : List A) → [] ++ ρ ≡ ρ
no-fields ρ = refl

-- A unary point branch binds slot zero, then calls the owner on the
-- newest slot. A nested constructor has its own field and environment.
-- Each clause is checked under its own patterns before the case tree is
-- built. An earlier clause's split does not refine a later clause's body.
module OwnContext where
  data Empty : Set where

  data Dec (P : Set) : Set where
    yes : P → Dec P
    no : (P → Empty) → Dec P

  record Two : Set where
    constructor _,_
    field
      first second : ℕ

  -- In the shared branch the first clause unified c with c′. The second
  -- clause keeps them apart, so its pattern lambda needs no K.
  decide-two : ∀ {c c′ p p′ : ℕ} → Dec (c ≡ c′) → Dec (p ≡ p′) →
    Dec (_≡_ {A = Two} (c , p) (c′ , p′))
  decide-two (yes refl) (yes refl) = yes refl
  decide-two (yes _) (no ne) = no (λ { refl → ne refl })
  decide-two (no ne) _ = no (λ { refl → ne refl })

  -- The clauses of a with-function are checked the same way.
  decide-lists : ((x y : ℕ) → Dec (x ≡ y)) → (xs ys : List ℕ) → Dec (xs ≡ ys)
  decide-lists eq [] [] = yes refl
  decide-lists eq [] (d ∷ ds) = no (λ ())
  decide-lists eq (c ∷ cs) [] = no (λ ())
  decide-lists eq (c ∷ cs) (d ∷ ds) with eq c d | decide-lists eq cs ds
  ... | yes refl | yes refl = yes refl
  ... | no ¬p | _ = no (λ { refl → ¬p refl })
  ... | yes p | no ¬q = no (λ { refl → ¬q refl })

module UnaryPoint (V R : Set) (owner : V → R) where
  call : List V → Maybe R
  call ρ with ρ ⟨ zero ⟩
  ... | nothing = nothing
  ... | just x = just (owner x)

  bind : List V → Maybe R
  bind ρ with ρ ⟨ zero ⟩
  ... | nothing = nothing
  ... | just x = call (x ∷ ρ)

  bound-field : ∀ x ρ → bind (x ∷ ρ) ≡ just (owner x)
  bound-field x ρ = refl

  -- Suppose the outer point has already reduced to owner (step x).
  -- The checked inner branch supplies the same result as owner x.
  nested : (step : V → V) →
    (∀ x → just (owner (step x)) ≡ bind (x ∷ step x ∷ [])) →
    ∀ x ρ → bind (step x ∷ ρ) ≡ just (owner x)
  nested step checked x ρ = checked x

  -- Each label records one checked branch. Different constructors
  -- may appear at consecutive positions.
  module Chain (Label : Set) (wrap : Label → V → V)
               (checked : ∀ i x → just (owner (wrap i x)) ≡ bind (x ∷ [])) where
    build : List Label → V → V
    build [] x = x
    build (i ∷ is) x = wrap i (build is x)

    join : ∀ {x y z : Maybe R} → x ≡ y → y ≡ z → x ≡ z
    join refl p = p

    peel : ∀ is x → just (owner (build is x)) ≡ just (owner x)
    peel [] x = refl
    peel (i ∷ is) x = join (checked i (build is x)) (peel is x)

-- The owner of a clause takes its free prefix followed by the arguments
-- introduced by the clause compiler. Both exposed slots and the environment
-- are newest first. A split extends the environment with constructor fields
-- without introducing owner arguments.
module NestedOwner (V : Set) where
  open import Agda.Builtin.Nat using (_-_; _<_)
  open import Agda.Builtin.Bool using (false; true)

  -- Slots count from the oldest binding. Read them as de Bruijn indices.
  read : List V → ℕ → Maybe V
  read ρ i with i < size ρ
  ... | true = ρ ⟨ size ρ - suc i ⟩
  ... | false = nothing

  self : ∀ i → (i < suc i) ≡ true
  self zero = refl
  self (suc i) = self i

  difference : ∀ i → (i - i) ≡ 0
  difference zero = refl
  difference (suc i) = difference i

  latest : ∀ x ρ → read (x ∷ ρ) (size ρ) ≡ just x
  latest x ρ rewrite self (size ρ) | difference (size ρ) = refl

  older : ∀ i n → (i < n) ≡ true → (i < suc n) ≡ true
  older zero (suc n) lt = refl
  older (suc i) (suc n) lt = older i n lt

  shift : ∀ i n → (i < n) ≡ true → (suc n - suc i) ≡ suc (n - suc i)
  shift zero (suc n) lt = refl
  shift (suc i) (suc n) lt = shift i n lt

  stable : ∀ x ρ i → (i < size ρ) ≡ true → read (x ∷ ρ) i ≡ read ρ i
  stable x ρ i lt rewrite older i (size ρ) lt | lt | shift i (size ρ) lt = refl

  -- Gather newest first, prepending to the result to restore call order.
  prefix : ℕ → List ℕ
  prefix zero = []
  prefix (suc n) = n ∷ prefix n

  gather : List V → List ℕ → List V → Maybe (List V)
  gather ρ [] args = just args
  gather ρ (i ∷ slots) args with read ρ i
  ... | nothing = nothing
  ... | just x = gather ρ slots (x ∷ args)

  owner : List V → ℕ → List ℕ → Maybe (List V)
  owner ρ free exposed = gather ρ (exposed ++ prefix free) []

  data Selects (ρ : List V) : List ℕ → List V → Set where
    done : Selects ρ [] []
    keep : ∀ {i slots x xs} → (i < size ρ) ≡ true → read ρ i ≡ just x →
      Selects ρ slots xs → Selects ρ (i ∷ slots) (x ∷ xs)

  extend : ∀ x {ρ slots xs} → Selects ρ slots xs → Selects (x ∷ ρ) slots xs
  extend x done = done
  extend x {ρ} (keep {i} lt ok rest) =
    keep (older i (size ρ) lt) (same ok) (extend x rest)
    where
      same : ∀ {y} → read ρ i ≡ just y → read (x ∷ ρ) i ≡ just y
      same eq rewrite stable x ρ i lt = eq

  expose : ∀ x {ρ slots xs} → Selects ρ slots xs →
    Selects (x ∷ ρ) (size ρ ∷ slots) (x ∷ xs)
  expose x {ρ} rest = keep (self (size ρ)) (latest x ρ) (extend x rest)

  free-prefix : ∀ ρ → Selects ρ (prefix (size ρ)) ρ
  free-prefix [] = done
  free-prefix (x ∷ ρ) = expose x (free-prefix ρ)

  skip : ∀ fs {ρ slots xs} → Selects ρ slots xs → Selects (fs ++ ρ) slots xs
  skip [] rest = rest
  skip (x ∷ fs) rest = extend x (skip fs rest)

  reverse-onto : List V → List V → List V
  reverse-onto [] ys = ys
  reverse-onto (x ∷ xs) ys = reverse-onto xs (x ∷ ys)

  correct : ∀ {ρ slots xs} → Selects ρ slots xs → ∀ args →
    gather ρ slots args ≡ just (reverse-onto xs args)
  correct done args = refl
  correct (keep {x = x} lt ok rest) args rewrite ok = correct rest (x ∷ args)

  -- The path split is on the newest exposed argument. Substitute its
  -- endpoint before entering the point branch. The branch may itself
  -- bind more fields. A recursive field endpoint binds none.
  substitute : V → List V → List V
  substitute end [] = []
  substitute end (_ ∷ ρ) = end ∷ ρ

  endpoint : ∀ {ρ free exposed xs} → Selects ρ (exposed ++ prefix free) xs →
    ∀ path end fields →
    owner (fields ++ substitute end (path ∷ ρ)) free (size ρ ∷ exposed) ≡
      just (reverse-onto xs (end ∷ []))
  endpoint selected path end fields = correct (skip fields (expose end selected)) []

  -- A point split precedes a recursive split, as in the second clause
  -- of propositional truncation's rec2. Keep the refined point argument
  -- itself, skip all its fields, and use either endpoint for the path.
  nested : ∀ {ρ free exposed xs} → Selects ρ (exposed ++ prefix free) xs →
    ∀ point fs path end fields →
    owner (fields ++ substitute end (path ∷ (fs ++ point ∷ ρ))) free
      (size (fs ++ point ∷ ρ) ∷ size ρ ∷ exposed) ≡
      just (reverse-onto xs (point ∷ end ∷ []))
  nested {free = free} {exposed} selected point fs path end fields =
    endpoint {free = free} {exposed = _ ∷ exposed}
      (skip fs (expose point selected)) path end fields

  -- A free prefix and two ordinary arguments precede the two splits.
  -- The earlier constructor field must never displace the endpoint.
  rec2 : ∀ context prop f point x path end →
    owner (substitute end (path ∷ x ∷ point ∷ f ∷ prop ∷ context ∷ []))
      1 (5 ∷ 3 ∷ 2 ∷ 1 ∷ []) ≡
      just (context ∷ prop ∷ f ∷ point ∷ end ∷ [])
  rec2 context prop f point x path end =
    nested {free = 1} {exposed = 2 ∷ 1 ∷ []}
      (expose f (expose prop (free-prefix (context ∷ []))))
      point (x ∷ []) path end []

  -- Even if the point field x and the endpoint happen to coincide,
  -- reversing the entire environment supplies one argument too many.
  data Empty : Set where

  extra-argument : ∀ context prop f point x path end →
    reverse-onto (substitute end (path ∷ x ∷ point ∷ f ∷ prop ∷ context ∷ [])) []
      ≡ (context ∷ prop ∷ f ∷ point ∷ end ∷ []) → Empty
  extra-argument context prop f point x path end ()

------------------------------------------------------------------------
-- A set-truncation square binds two interval variables. Restricting one
-- leaves the other available to the path and the clause body.
module SquareSplit where
  data I : Set where
    i0 i1 : I
    neutral : ℕ → I

  record Boundary (V : Set) : Set where
    constructor sides
    field
      x y : V
      p q : I → V
      p0 : p i0 ≡ x
      p1 : p i1 ≡ y
      q0 : q i0 ≡ x
      q1 : q i1 ≡ y

  open Boundary using (x; y; p; q; p0; p1; q0; q1)

  -- Reduce the first path application before the second. When neither
  -- coordinate is fixed the interior value is arbitrary.
  squash : Boundary A → (ℕ → ℕ → A) → I → I → A
  squash b fill i0 j = p b j
  squash b fill i1 j = q b j
  squash b fill (neutral i) i0 = x b
  squash b fill (neutral i) i1 = y b
  squash b fill (neutral i) (neutral j) = fill i j

  data Face : Set where
    fix-i0 fix-i1 fix-j0 fix-j1 : Face

  restrict : (I → I → A) → Face → I → A
  restrict body fix-i0 j = body i0 j
  restrict body fix-i1 j = body i1 j
  restrict body fix-j0 i = body i i0
  restrict body fix-j1 i = body i i1

  argument : Boundary A → Face → I → A
  argument b fix-i0 j = p b j
  argument b fix-i1 j = q b j
  argument b fix-j0 i = x b
  argument b fix-j1 i = y b

  -- At a corner either restriction gives the same owner argument.
  face-value : ∀ (b : Boundary A) fill f t →
    restrict (squash b fill) f t ≡ argument b f t
  face-value b fill fix-i0 j = refl
  face-value b fill fix-i1 j = refl
  face-value b fill fix-j0 i0 = p0 b
  face-value b fill fix-j0 i1 = q0 b
  face-value b fill fix-j0 (neutral i) = refl
  face-value b fill fix-j1 i0 = p1 b
  face-value b fill fix-j1 i1 = q1 b
  face-value b fill fix-j1 (neutral i) = refl

  module Branch {V W : Set} (b : Boundary V) (call : V → W) (body : I → I → W) where
    -- These are the four obligations generated before checking the body.
    Checked : Set
    Checked = ∀ f t → restrict body f t ≡ call (argument b f t)

    Preserves : Set
    Preserves = ∀ fill f t → restrict body f t ≡ call (restrict (squash b fill) f t)

    sound : Checked → Preserves
    sound ok fill f t rewrite face-value b fill f t = ok f t

    complete : Preserves → Checked
    complete ok f t with ok (λ _ _ → x b) f t
    ... | eq rewrite face-value b (λ _ _ → x b) f t = eq

  -- The recursor fills a square between the images of p and q.
  -- Any choice of interior for that square meets the obligations.
  module Recursor {V W : Set} (b : Boundary V) (call : V → W) where
    cong : ∀ {u v} → u ≡ v → call u ≡ call v
    cong refl = refl

    image : Boundary W
    image = sides (call (x b)) (call (y b))
      (λ j → call (p b j)) (λ j → call (q b j))
      (cong (p0 b)) (cong (p1 b)) (cong (q0 b)) (cong (q1 b))

    checked : ∀ fill → Branch.Checked b call (squash image fill)
    checked fill fix-i0 j = face-value image fill fix-i0 j
    checked fill fix-i1 j = face-value image fill fix-i1 j
    checked fill fix-j0 i = face-value image fill fix-j0 i
    checked fill fix-j1 i = face-value image fill fix-j1 i

    preserves : ∀ fill → Branch.Preserves b call (squash image fill)
    preserves fill = Branch.sound b call (squash image fill) (checked fill)

  -- Substituting the face argument in the exposed slot reconstructs
  -- the call on the reduced square. Neither interval is an owner slot.
  module Calls (V : Set) where
    open NestedOwner V using (prefix; owner; Selects; reverse-onto; substitute; endpoint;
                              correct; skip; extend; expose)

    face-call : ∀ {ρ free exposed xs} → Selects ρ (exposed ++ prefix free) xs →
      ∀ (b : Boundary V) fill f t path →
      owner (substitute (argument b f t) (path ∷ ρ)) free (size ρ ∷ exposed) ≡
        just (reverse-onto xs (restrict (squash b fill) f t ∷ []))
    face-call {free = free} {exposed} selected b fill f t path
      rewrite face-value b fill f t =
      endpoint {free = free} {exposed} selected path (argument b f t) []

    -- A nested square refines a field of the exposed argument. On
    -- each face pass the rebuilt constructor to the owner, skipping
    -- the field itself and all other bindings introduced by the split.
    field-call : ∀ {ρ free exposed xs} → Selects ρ (exposed ++ prefix free) xs →
      ∀ (wrap : V → V) (b : Boundary V) fill f t fields →
      owner (fields ++ argument b f t ∷ wrap (argument b f t) ∷ ρ)
            free (size ρ ∷ exposed) ≡
        just (reverse-onto xs (wrap (restrict (squash b fill) f t) ∷ []))
    field-call selected wrap b fill f t fields
      rewrite face-value b fill f t =
      correct (skip fields (extend (argument b f t)
        (expose (wrap (argument b f t)) selected))) []

  module CornersOnly where
    -- Both paths run from 0 to 1, with different values in the interior.
    edge : ℕ → I → ℕ
    edge n i0 = 0
    edge n i1 = 1
    edge n (neutral _) = n

    square : Boundary ℕ
    square = sides 0 1 (edge 2) (edge 3) refl refl refl refl

    -- With the identity owner, always taking q j misses the i0 face.
    wrong : I → I → ℕ
    wrong i j = q square j

    data End : I → Set where
      low : End i0
      high : End i1

    corners : ∀ f t → End t → restrict wrong f t ≡ argument square f t
    corners fix-i0 i0 low = refl
    corners fix-i0 i1 high = refl
    corners fix-i1 t _ = refl
    corners fix-j0 t _ = refl
    corners fix-j1 t _ = refl

    data Empty : Set where

    distinct : 3 ≡ 2 → Empty
    distinct ()

    fails : Branch.Checked square (λ u → u) wrong → Empty
    fails ok = distinct (ok fix-i0 (neutral 0))

-- Coverage, the order of splits, and the refinement of types are covered by
-- the executable cases; this proves only that slots are addressed correctly.

module DependentCoverage where
  data Fin : ℕ → Set where
    fzero : {n : ℕ} → Fin (suc n)
    fsuc : {n : ℕ} → Fin n → Fin (suc n)

  rank : {n : ℕ} → Fin n → ℕ
  rank fzero = zero
  rank (fsuc i) = suc (rank i)

  -- Only fzero needs to inspect the predecessor of the index.
  -- The fsuc equation must compute even when that predecessor is open.
  last-rank : {n : ℕ} → Fin n → ℕ
  last-rank {suc zero} fzero = zero
  last-rank {suc (suc n)} fzero = suc n
  last-rank (fsuc i) = suc (last-rank i)

  last-rank-step : ∀ {n} (i : Fin n) → last-rank (fsuc i) ≡ suc (last-rank i)
  last-rank-step i = refl

  -- Splitting i in the n = zero branch makes its fsuc field or the final
  -- argument empty.
  covered : (n : ℕ) → (i : Fin (suc n)) → Fin (rank i) → ℕ
  covered (suc n) (fsuc i) j = suc zero

  covered-value : covered (suc zero) (fsuc fzero) fzero ≡ suc zero
  covered-value = refl

  data _≤_ : ℕ → ℕ → Set where
    z≤n : {n : ℕ} → zero ≤ n
    s≤s : {m n : ℕ} → m ≤ n → suc m ≤ suc n

  -- The constructor index makes m a successor, so a proof of m ≤ zero
  -- cannot appear in the n = zero branch.
  weaken : {m n : ℕ} → Fin m → .(m ≤ n) → Fin n
  weaken {n = suc n} fzero _ = fzero
  weaken {n = suc n} (fsuc i) _ = fzero

  weaken-value : rank (weaken {m = 1} {n = 1} fzero (s≤s z≤n)) ≡ zero
  weaken-value = refl

------------------------------------------------------------------------
-- Split order decides which open calls reduce

-- Clause compilation keeps a matrix: each remaining clause has its pending
-- (pattern, value) pairs. For strict patterns Agda splits at the leftmost
-- constructor of the first remaining clause. Its field pairs take its
-- place (`in-place`). agx once appended them at the end (`append`). The
-- model represents constructors by numbers, values as constructor trees
-- with `neutral` leaves for stuck terms, and eta-expands a neutral value at
-- a record constructor pattern. It proves that both orders agree with
-- first-match semantics on closed arguments (`closed-first-match`), so the
-- order matters only for open calls, and it computes the call from
-- decision 0419 that pinned Agda 2.8.0 leaves stuck and the append order
-- reduces. The model gives each row its own copy of the values and assumes
-- the rows agree on them; it omits types, absurd and literal patterns, and
-- the case-tree data structure. It is a specification of the split order,
-- not a refinement proof of clauses.ml; the owned fixtures
-- split_order_fields.agda and split_order_stuck.agda are the executable
-- conformance checks.

module SplitOrder where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.Nat using (_==_)
  open import Agda.Builtin.Sigma using (Σ; _,_)

  infixr 4 _×_
  _×_ : Set → Set → Set
  A × B = Σ A (λ _ → B)

  data Pat : Set where
    var : Pat
    pcon : ℕ → List Pat → Pat

  data Val : Set where
    neutral : Val
    vcon : ℕ → List Val → Val

  Cell : Set
  Cell = Pat × Val

  Row : Set
  Row = ℕ × List Cell

  infixr 6 _∧_
  _∧_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ b = false

  match : Pat → Val → Bool
  matches : List Pat → List Val → Bool
  match var v = true
  match (pcon c ps) neutral = false
  match (pcon c ps) (vcon d vs) = (c == d) ∧ matches ps vs
  matches [] [] = true
  matches [] (v ∷ vs) = false
  matches (p ∷ ps) [] = false
  matches (p ∷ ps) (v ∷ vs) = match p v ∧ matches ps vs

  all : (Cell → Bool) → List Cell → Bool
  all f [] = true
  all f (x ∷ xs) = f x ∧ all f xs

  pair-holds : Cell → Bool
  pair-holds (p , v) = match p v

  data Result : Set where
    matched : ℕ → Result
    no-match stuck out-of-fuel : Result

  -- The reference semantics: the first clause whose patterns all match.
  first-match : List Row → Result
  first-match [] = no-match
  first-match ((k , xs) ∷ rows) with all pair-holds xs
  ... | true = matched k
  ... | false = first-match rows

  -- The leftmost constructor pattern of a row and the pair holding it.
  locate : List Cell → Maybe (ℕ × Cell)
  locate [] = nothing
  locate ((pcon c ps , v) ∷ xs) = just (zero , (pcon c ps , v))
  locate ((var , v) ∷ xs) with locate xs
  ... | nothing = nothing
  ... | just (i , x) = just (suc i , x)

  cut : ℕ → List Cell → Maybe (List Cell × Cell × List Cell)
  cut i [] = nothing
  cut zero (x ∷ xs) = just ([] , x , xs)
  cut (suc i) (x ∷ xs) with cut i xs
  ... | nothing = nothing
  ... | just (pre , y , post) = just (x ∷ pre , y , post)

  data Mode : Set where
    in-place append : Mode

  place : Mode → List Cell → List Cell → List Cell → List Cell
  place in-place pre fields post = pre ++ (fields ++ post)
  place append pre fields post = pre ++ (post ++ fields)

  zip-exact : List Pat → List Val → Maybe (List Cell)
  zip-exact [] [] = just []
  zip-exact [] (v ∷ vs) = nothing
  zip-exact (p ∷ ps) [] = nothing
  zip-exact (p ∷ ps) (v ∷ vs) with zip-exact ps vs
  ... | nothing = nothing
  ... | just zs = just ((p , v) ∷ zs)

  vars : List Val → List Cell
  vars [] = []
  vars (v ∷ vs) = (var , v) ∷ vars vs

  data Split : Set where
    mismatch unchanged : Split
    fields : List Cell → Split

  -- How one pair responds to a split at its position.
  split-pair : Pat → Val → Split
  split-pair p neutral = unchanged
  split-pair var (vcon d ws) = fields (vars ws)
  split-pair (pcon c ps) (vcon d ws) with c == d
  ... | false = mismatch
  ... | true with zip-exact ps ws
  ...   | nothing = mismatch
  ...   | just zs = fields zs

  data Step : Set where
    dropped : Step
    kept : List Cell → Step

  step-row : Mode → ℕ → List Cell → Step
  step-row mode i xs with cut i xs
  ... | nothing = kept xs
  ... | just (pre , (p , v) , post) with split-pair p v
  ...   | mismatch = dropped
  ...   | unchanged = kept xs
  ...   | fields zs = kept (place mode pre zs post)

  step : Mode → ℕ → List Row → List Row
  step mode i [] = []
  step mode i ((k , xs) ∷ rows) with step-row mode i xs
  ... | dropped = step mode i rows
  ... | kept ys = (k , ys) ∷ step mode i rows

  -- Eta expansion of a neutral record value: one neutral per field.
  neutrals : List Pat → List Val
  neutrals [] = []
  neutrals (p ∷ ps) = neutral ∷ neutrals ps

  set-value : ℕ → Val → List Cell → List Cell
  set-value i w [] = []
  set-value zero w ((p , v) ∷ xs) = (p , w) ∷ xs
  set-value (suc i) w (x ∷ xs) = x ∷ set-value i w xs

  eta : ℕ → Val → List Row → List Row
  eta i w [] = []
  eta i w ((k , xs) ∷ rows) = (k , set-value i w xs) ∷ eta i w rows

  -- Case-tree evaluation of the matrix; `record?` marks eta records.
  eval : (ℕ → Bool) → Mode → ℕ → List Row → Result
  eval record? mode zero rows = out-of-fuel
  eval record? mode (suc fuel) [] = no-match
  eval record? mode (suc fuel) ((k , xs) ∷ rows) with locate xs
  ... | nothing = matched k
  ... | just (i , (p , vcon d ws)) = eval record? mode fuel (step mode i ((k , xs) ∷ rows))
  ... | just (i , (var , neutral)) = stuck
  ... | just (i , (pcon c ps , neutral)) with record? c
  ...   | false = stuck
  ...   | true =
    eval record? mode fuel (step mode i (eta i (vcon c (neutrals ps)) ((k , xs) ∷ rows)))

  ----------------------------------------------------------------------
  -- The call of decision 0419

  -- true false nothing just raised checked q
  ⊤′ ⊥′ none some raised checked q : ℕ
  ⊤′ = 0
  ⊥′ = 1
  none = 2
  some = 3
  raised = 4
  checked = 5
  q = 6

  is-q : ℕ → Bool
  is-q c = c == q

  -- h x raised = true
  -- h (q (just b)) (checked true) = b
  -- h (q nothing) (checked true) = true
  -- h x (checked false) = false
  h : Val → Val → List Row
  h x c =
    (1 , (var , x) ∷ (pcon raised [] , c) ∷ []) ∷
    (2 , (pcon q (pcon some (var ∷ []) ∷ []) , x) ∷ (pcon checked (pcon ⊤′ [] ∷ []) , c) ∷ []) ∷
    (3 , (pcon q (pcon none [] ∷ []) , x) ∷ (pcon checked (pcon ⊤′ [] ∷ []) , c) ∷ []) ∷
    (4 , (var , x) ∷ (pcon checked (pcon ⊥′ [] ∷ []) , c) ∷ []) ∷
    []

  checked-false : Val
  checked-false = vcon checked (vcon ⊥′ [] ∷ [])

  -- Agda's order splits the record field before the Bool: the call is stuck.
  open-stuck : eval is-q in-place 10 (h neutral checked-false) ≡ stuck
  open-stuck = refl

  -- Appending the fields splits the Bool first and reaches the last clause.
  open-append : eval is-q append 10 (h neutral checked-false) ≡ matched 4
  open-append = refl

  -- With the record's field known, both orders reach the last clause.
  known-field : ∀ mode →
    eval is-q mode 10 (h (vcon q (vcon none [] ∷ [])) checked-false) ≡ matched 4
  known-field in-place = refl
  known-field append = refl

  ----------------------------------------------------------------------
  -- Both orders agree with first-match semantics on closed arguments

  closed : Val → Bool
  closed-all : List Val → Bool
  closed neutral = false
  closed (vcon d vs) = closed-all vs
  closed-all [] = true
  closed-all (v ∷ vs) = closed v ∧ closed-all vs

  pair-closed : Cell → Bool
  pair-closed (p , v) = closed v

  rows-closed : List Row → Bool
  rows-closed [] = true
  rows-closed ((k , xs) ∷ rows) = all pair-closed xs ∧ rows-closed rows

  data _⊎_ (A B : Set) : Set where
    inj₁ : A → A ⊎ B
    inj₂ : B → A ⊎ B

  data ⊥ : Set where

  ∧-false : ∀ b → (b ∧ false) ≡ false
  ∧-false true = refl
  ∧-false false = refl

  ∧-assoc : ∀ a b c → ((a ∧ b) ∧ c) ≡ (a ∧ (b ∧ c))
  ∧-assoc true b c = refl
  ∧-assoc false b c = refl

  ∧-comm : ∀ a b → (a ∧ b) ≡ (b ∧ a)
  ∧-comm true true = refl
  ∧-comm true false = refl
  ∧-comm false true = refl
  ∧-comm false false = refl

  ∧-left : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
  ∧-left {true} p = refl
  ∧-left {false} ()

  ∧-right : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
  ∧-right {true} p = p
  ∧-right {false} ()

  cong : ∀ {X Y : Set} (f : X → Y) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl

  trans : ∀ {X : Set} {x y z : X} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  sym : ∀ {X : Set} {x y : X} → x ≡ y → y ≡ x
  sym refl = refl

  all-++ : ∀ f xs ys → all f (xs ++ ys) ≡ (all f xs ∧ all f ys)
  all-++ f [] ys = refl
  all-++ f (x ∷ xs) ys rewrite all-++ f xs ys = sym (∧-assoc (f x) (all f xs) (all f ys))

  -- A split position reassembles the row.
  cut-sound : ∀ i xs {pre x post} → cut i xs ≡ just (pre , x , post) →
    xs ≡ pre ++ (x ∷ post)
  cut-sound i [] ()
  cut-sound zero (x ∷ xs) refl = refl
  cut-sound (suc i) (x ∷ xs) found with cut i xs in at
  cut-sound (suc i) (x ∷ xs) () | nothing
  cut-sound (suc i) (x ∷ xs) refl | just (pre , y , post) = cong (x ∷_) (cut-sound i xs at)

  -- Placing the fields anywhere keeps the conjunction of the row.
  all-place : ∀ f mode pre zs post →
    all f (place mode pre zs post) ≡ (all f pre ∧ (all f zs ∧ all f post))
  all-place f in-place pre zs post
    rewrite all-++ f pre (zs ++ post) | all-++ f zs post = refl
  all-place f append pre zs post
    rewrite all-++ f pre (post ++ zs) | all-++ f post zs | ∧-comm (all f post) (all f zs) = refl

  all-cut : ∀ f pre x post → all f (pre ++ (x ∷ post)) ≡ (all f pre ∧ (f x ∧ all f post))
  all-cut f pre x post = all-++ f pre (x ∷ post)

  vars-hold : ∀ ws → all pair-holds (vars ws) ≡ true
  vars-hold [] = refl
  vars-hold (w ∷ ws) = vars-hold ws

  vars-closed : ∀ ws → all pair-closed (vars ws) ≡ closed-all ws
  vars-closed [] = refl
  vars-closed (w ∷ ws) rewrite vars-closed ws = refl

  zip-none : ∀ ps ws → zip-exact ps ws ≡ nothing → matches ps ws ≡ false
  zip-none [] [] ()
  zip-none [] (w ∷ ws) refl = refl
  zip-none (p ∷ ps) [] refl = refl
  zip-none (p ∷ ps) (w ∷ ws) none with zip-exact ps ws in at
  ... | nothing rewrite zip-none ps ws at = ∧-false (match p w)
  zip-none (p ∷ ps) (w ∷ ws) () | just zs

  zip-holds : ∀ ps ws {zs} → zip-exact ps ws ≡ just zs → all pair-holds zs ≡ matches ps ws
  zip-holds [] [] refl = refl
  zip-holds [] (w ∷ ws) ()
  zip-holds (p ∷ ps) [] ()
  zip-holds (p ∷ ps) (w ∷ ws) found with zip-exact ps ws in at
  zip-holds (p ∷ ps) (w ∷ ws) () | nothing
  zip-holds (p ∷ ps) (w ∷ ws) refl | just zs = cong (match p w ∧_) (zip-holds ps ws at)

  zip-closed : ∀ ps ws {zs} → zip-exact ps ws ≡ just zs → all pair-closed zs ≡ closed-all ws
  zip-closed [] [] refl = refl
  zip-closed [] (w ∷ ws) ()
  zip-closed (p ∷ ps) [] ()
  zip-closed (p ∷ ps) (w ∷ ws) found with zip-exact ps ws in at
  zip-closed (p ∷ ps) (w ∷ ws) () | nothing
  zip-closed (p ∷ ps) (w ∷ ws) refl | just zs = cong (closed w ∧_) (zip-closed ps ws at)

  -- What a pair's split says about the pair.
  data SplitSpec (p : Pat) (v : Val) : Split → Set where
    mismatch-spec : match p v ≡ false → SplitSpec p v mismatch
    unchanged-spec : SplitSpec p v unchanged
    fields-spec : ∀ {zs} → all pair-holds zs ≡ match p v →
      all pair-closed zs ≡ closed v → SplitSpec p v (fields zs)

  split-spec : ∀ p v → SplitSpec p v (split-pair p v)
  split-spec var neutral = unchanged-spec
  split-spec (pcon c ps) neutral = unchanged-spec
  split-spec var (vcon d ws) = fields-spec (vars-hold ws) (vars-closed ws)
  split-spec (pcon c ps) (vcon d ws) with c == d in same
  ... | false = mismatch-spec (cong (_∧ matches ps ws) same)
  ... | true with zip-exact ps ws in at
  ...   | nothing =
    mismatch-spec (trans (cong (_∧ matches ps ws) same) (zip-none ps ws at))
  ...   | just zs =
    fields-spec (trans (zip-holds ps ws at) (sym (cong (_∧ matches ps ws) same)))
      (zip-closed ps ws at)

  -- What a row's step says about the row.
  data StepSpec (xs : List Cell) : Step → Set where
    dropped-spec : all pair-holds xs ≡ false → StepSpec xs dropped
    kept-spec : ∀ {ys} → all pair-holds ys ≡ all pair-holds xs →
      (all pair-closed xs ≡ true → all pair-closed ys ≡ true) → StepSpec xs (kept ys)

  keep-closed : ∀ pre p v post zs mode →
    all pair-closed zs ≡ closed v →
    all pair-closed (pre ++ ((p , v) ∷ post)) ≡ true →
    all pair-closed (place mode pre zs post) ≡ true
  keep-closed pre p v post zs mode same whole
    rewrite all-place pair-closed mode pre zs post | same
          | sym (all-cut pair-closed pre (p , v) post) = whole

  step-spec : ∀ mode i xs → StepSpec xs (step-row mode i xs)
  step-spec mode i xs with cut i xs in at
  ... | nothing = kept-spec refl (λ c → c)
  ... | just (pre , (p , v) , post) with split-pair p v | split-spec p v
  ...   | mismatch | mismatch-spec no
    rewrite cut-sound i xs at =
    dropped-spec
      (trans (all-cut pair-holds pre (p , v) post)
        (trans (cong (λ b → all pair-holds pre ∧ (b ∧ all pair-holds post)) no)
          (∧-false (all pair-holds pre))))
  ...   | unchanged | unchanged-spec = kept-spec refl (λ c → c)
  ...   | fields zs | fields-spec holds-zs closed-zs
    rewrite cut-sound i xs at =
    kept-spec
      (trans (all-place pair-holds mode pre zs post)
        (trans (cong (λ b → all pair-holds pre ∧ (b ∧ all pair-holds post)) holds-zs)
          (sym (all-cut pair-holds pre (p , v) post))))
      (keep-closed pre p v post zs mode closed-zs)

  -- A step keeps the first match and closedness.
  step-first : ∀ mode i rows → first-match (step mode i rows) ≡ first-match rows
  step-first mode i [] = refl
  step-first mode i ((k , xs) ∷ rows) with step-row mode i xs | step-spec mode i xs
  ... | dropped | dropped-spec no rewrite no = step-first mode i rows
  ... | kept ys | kept-spec same closes rewrite same with all pair-holds xs
  ...   | true = refl
  ...   | false = step-first mode i rows

  step-closed : ∀ mode i rows → rows-closed rows ≡ true → rows-closed (step mode i rows) ≡ true
  step-closed mode i [] c = refl
  step-closed mode i ((k , xs) ∷ rows) c with step-row mode i xs | step-spec mode i xs
  ... | dropped | dropped-spec no = step-closed mode i rows (∧-right c)
  ... | kept ys | kept-spec same closes =
    cong₂∧ (closes (∧-left c)) (step-closed mode i rows (∧-right c))
    where
    cong₂∧ : ∀ {a b} → a ≡ true → b ≡ true → (a ∧ b) ≡ true
    cong₂∧ refl refl = refl

  -- With no constructor pattern left, every pair of the row matches.
  locate-none : ∀ xs → locate xs ≡ nothing → all pair-holds xs ≡ true
  locate-none [] refl = refl
  locate-none ((pcon c ps , v) ∷ xs) ()
  locate-none ((var , v) ∷ xs) none with locate xs in at
  ... | nothing = locate-none xs at
  locate-none ((var , v) ∷ xs) () | just _

  -- The located pair is one of the row's pairs, so its value is closed.
  locate-closed : ∀ xs {i p v} → locate xs ≡ just (i , (p , v)) →
    all pair-closed xs ≡ true → closed v ≡ true
  locate-closed [] ()
  locate-closed ((pcon c ps , v) ∷ xs) refl cl = ∧-left cl
  locate-closed ((var , w) ∷ xs) found cl with locate xs in at
  locate-closed ((var , w) ∷ xs) () cl | nothing
  locate-closed ((var , w) ∷ xs) refl cl | just (j , (p′ , v′)) =
    locate-closed xs at (∧-right cl)

  first-closed : ∀ {k xs rows} → rows-closed ((k , xs) ∷ rows) ≡ true → all pair-closed xs ≡ true
  first-closed c = ∧-left c

  -- On closed arguments, either order returns the first matching clause.
  closed-first-match : ∀ record? mode fuel rows → rows-closed rows ≡ true →
    (eval record? mode fuel rows ≡ out-of-fuel) ⊎ (eval record? mode fuel rows ≡ first-match rows)
  closed-first-match record? mode zero rows c = inj₁ refl
  closed-first-match record? mode (suc fuel) [] c = inj₂ refl
  closed-first-match record? mode (suc fuel) ((k , xs) ∷ rows) c with locate xs in at
  ... | nothing rewrite locate-none xs at = inj₂ refl
  ... | just (i , (p , vcon d ws))
    with closed-first-match record? mode fuel (step mode i ((k , xs) ∷ rows))
           (step-closed mode i ((k , xs) ∷ rows) c)
  ...   | inj₁ out = inj₁ out
  ...   | inj₂ same = inj₂ (trans same (step-first mode i ((k , xs) ∷ rows)))
  closed-first-match record? mode (suc fuel) ((k , xs) ∷ rows) c | just (i , (p , neutral))
    with locate-closed xs at (first-closed {k} {xs} {rows} c)
  ... | ()

  ----------------------------------------------------------------------
  -- Every split removes a constructor pattern, so fuel is never short

  -- `eval` above takes fuel, and `closed-first-match` allows it to run
  -- out. Each split step either drops the first row or replaces the
  -- constructor pattern it split by that pattern's fields, and it never
  -- adds a constructor pattern to any row; eta expansion only replaces a
  -- value. So the number of constructor patterns in the matrix decreases
  -- at every step, and fuel one above that number is enough. With it,
  -- `closed-total` drops the out-of-fuel case of `closed-first-match`. The
  -- measure is about this model; the case-tree construction in
  -- `clauses.ml` is bounded by its own limits, which the model does not
  -- describe.

  mutual
    pat-size : Pat → ℕ
    pat-size var = 0
    pat-size (pcon c ps) = suc (pats-size ps)

    pats-size : List Pat → ℕ
    pats-size [] = 0
    pats-size (p ∷ ps) = pat-size p + pats-size ps

  cells-size : List Cell → ℕ
  cells-size [] = 0
  cells-size ((p , v) ∷ xs) = pat-size p + cells-size xs

  rows-size : List Row → ℕ
  rows-size [] = 0
  rows-size ((k , xs) ∷ rows) = cells-size xs + rows-size rows

  infix 4 _≤_
  data _≤_ : ℕ → ℕ → Set where
    z≤n : ∀ {n} → zero ≤ n
    s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

  ≤-refl : ∀ {n} → n ≤ n
  ≤-refl {zero} = z≤n
  ≤-refl {suc n} = s≤s ≤-refl

  ≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
  ≤-trans z≤n q = z≤n
  ≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

  ≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
  ≤-step z≤n = z≤n
  ≤-step (s≤s p) = s≤s (≤-step p)

  ≡-≤ : ∀ {m n} → m ≡ n → m ≤ n
  ≡-≤ refl = ≤-refl

  +-suc : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc zero n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  +-zero : ∀ m → m + 0 ≡ m
  +-zero zero = refl
  +-zero (suc m) = cong suc (+-zero m)

  +-comm : ∀ m n → m + n ≡ n + m
  +-comm zero n = sym (+-zero n)
  +-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

  +-mono : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
  +-mono {zero} {b} z≤n q = ≤-trans q (left b)
    where
    left : ∀ b {d} → d ≤ b + d
    left zero = ≤-refl
    left (suc b) = ≤-step (left b)
  +-mono (s≤s p) q = s≤s (+-mono p q)

  cells-++ : ∀ xs ys → cells-size (xs ++ ys) ≡ cells-size xs + cells-size ys
  cells-++ [] ys = refl
  cells-++ ((p , v) ∷ xs) ys = trans (cong (pat-size p +_) (cells-++ xs ys)) (sym (+-assoc (pat-size p) _ _))
    where
    +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
    +-assoc zero b c = refl
    +-assoc (suc a) b c = cong suc (+-assoc a b c)

  place-size : ∀ mode pre zs post →
    cells-size (place mode pre zs post) ≡ cells-size pre + (cells-size zs + cells-size post)
  place-size in-place pre zs post =
    trans (cells-++ pre (zs ++ post)) (cong (cells-size pre +_) (cells-++ zs post))
  place-size append pre zs post =
    trans (cells-++ pre (post ++ zs))
      (cong (cells-size pre +_) (trans (cells-++ post zs) (+-comm (cells-size post) (cells-size zs))))

  cut-size : ∀ i xs {pre p v post} → cut i xs ≡ just (pre , (p , v) , post) →
    cells-size xs ≡ cells-size pre + (pat-size p + cells-size post)
  cut-size i xs {pre} {p} {v} {post} found =
    trans (cong cells-size (cut-sound i xs found)) (cells-++ pre ((p , v) ∷ post))

  vars-size : ∀ ws → cells-size (vars ws) ≡ 0
  vars-size [] = refl
  vars-size (w ∷ ws) = vars-size ws

  zip-size : ∀ ps ws {zs} → zip-exact ps ws ≡ just zs → cells-size zs ≡ pats-size ps
  zip-size [] [] refl = refl
  zip-size [] (w ∷ ws) ()
  zip-size (p ∷ ps) [] ()
  zip-size (p ∷ ps) (w ∷ ws) found with zip-exact ps ws in at
  zip-size (p ∷ ps) (w ∷ ws) () | nothing
  zip-size (p ∷ ps) (w ∷ ws) refl | just zs = cong (pat-size p +_) (zip-size ps ws at)

  data IsCon : Pat → Set where
    is-con : ∀ {c ps} → IsCon (pcon c ps)

  -- How a split pair's fields compare with its pattern.
  data SplitSize (p : Pat) (v : Val) : Split → Set where
    mismatch-size : SplitSize p v mismatch
    unchanged-size : v ≡ neutral → SplitSize p v unchanged
    fields-size : ∀ {zs} → cells-size zs ≤ pat-size p →
      (IsCon p → suc (cells-size zs) ≤ pat-size p) → SplitSize p v (fields zs)

  split-size : ∀ p v → SplitSize p v (split-pair p v)
  split-size var neutral = unchanged-size refl
  split-size (pcon c ps) neutral = unchanged-size refl
  split-size var (vcon d ws) =
    fields-size (≡-≤ (vars-size ws)) (λ ())
  split-size (pcon c ps) (vcon d ws) with c == d
  ... | false = mismatch-size
  ... | true with zip-exact ps ws in at
  ...   | nothing = mismatch-size
  ...   | just zs =
    fields-size (≤-step (≡-≤ (zip-size ps ws at))) (λ _ → s≤s (≡-≤ (zip-size ps ws at)))

  -- The row's split cell holds a constructor pattern and a constructor value.
  record Opened (i : ℕ) (xs : List Cell) : Set where
    constructor opened
    field
      {pre post} : List Cell
      {c d} : ℕ
      {ps} : List Pat
      {ws} : List Val
      found-cut : cut i xs ≡ just (pre , (pcon c ps , vcon d ws) , post)

  split-cell : Maybe (List Cell × Cell × List Cell) → Cell
  split-cell nothing = (var , neutral)
  split-cell (just (pre , x , post)) = x

  cell-pat : Cell → Pat
  cell-pat (p , v) = p

  cell-val : Cell → Val
  cell-val (p , v) = v

  data StepSize (i : ℕ) (xs : List Cell) : Step → Set where
    dropped-size : StepSize i xs dropped
    kept-size : ∀ {ys} → cells-size ys ≤ cells-size xs →
      (Opened i xs → suc (cells-size ys) ≤ cells-size xs) → StepSize i xs (kept ys)

  step-size : ∀ mode i xs → StepSize i xs (step-row mode i xs)
  step-size mode i xs with cut i xs in at
  ... | nothing = kept-size ≤-refl no-split
    where
    no-split : Opened i xs → suc (cells-size xs) ≤ cells-size xs
    no-split (opened found) with trans (sym at) found
    ... | ()
  ... | just (pre , (p , v) , post) with split-pair p v | split-size p v
  ...   | mismatch | mismatch-size = dropped-size
  ...   | unchanged | unchanged-size v-neutral = kept-size ≤-refl not-neutral
    where
    not-neutral : Opened i xs → suc (cells-size xs) ≤ cells-size xs
    not-neutral (opened found) with trans (sym v-neutral) (cong (λ m → cell-val (split-cell m)) (trans (sym at) found))
    ... | ()
  ...   | fields zs | fields-size fits strictly =
    kept-size
      (≤-trans (≡-≤ (place-size mode pre zs post))
        (≤-trans (+-mono (≤-refl {cells-size pre}) (+-mono fits (≤-refl {cells-size post})))
          (≡-≤ (sym (cut-size i xs at)))))
      shrinks
    where
    shrinks : Opened i xs → suc (cells-size (place mode pre zs post)) ≤ cells-size xs
    shrinks (opened found) with cong (λ m → cell-pat (split-cell m)) (trans (sym at) found)
    ... | refl =
      ≤-trans (≡-≤ (cong suc (place-size mode pre zs post)))
        (≤-trans (≡-≤ (sym (+-suc (cells-size pre) _)))
          (≤-trans (+-mono (≤-refl {cells-size pre})
                      (≤-trans (≡-≤ (cong suc (+-comm (cells-size zs) (cells-size post))))
                        (≤-trans (≡-≤ (sym (+-suc (cells-size post) (cells-size zs))))
                          (≤-trans (+-mono (≤-refl {cells-size post}) (strictly is-con))
                            (≡-≤ (+-comm (cells-size post) _))))))
            (≡-≤ (sym (cut-size i xs at)))))

  -- A matrix step never grows the measure …
  step-le : ∀ mode i rows → rows-size (step mode i rows) ≤ rows-size rows
  step-le mode i [] = z≤n
  step-le mode i ((k , xs) ∷ rows) with step-row mode i xs | step-size mode i xs
  ... | dropped | dropped-size = ≤-trans (step-le mode i rows) (right (cells-size xs))
    where
    right : ∀ a {b} → b ≤ a + b
    right zero = ≤-refl
    right (suc a) = ≤-step (right a)
  ... | kept ys | kept-size fits _ = +-mono fits (step-le mode i rows)

  opened-positive : ∀ {i xs} → Opened i xs → 1 ≤ cells-size xs
  opened-positive {i} {xs} (opened {pre} {post} {ps = ps} found) =
    ≤-trans (s≤s z≤n)
      (≤-trans (+-mono (z≤n {cells-size pre}) (s≤s (z≤n {pats-size ps + cells-size post})))
        (≡-≤ (sym (cut-size i xs found))))

  -- … and shrinks it when the first row's split cell is opened.
  step-lt : ∀ mode i k xs rows → Opened i xs →
    suc (rows-size (step mode i ((k , xs) ∷ rows))) ≤ rows-size ((k , xs) ∷ rows)
  step-lt mode i k xs rows open′ with step-row mode i xs | step-size mode i xs
  ... | dropped | dropped-size =
    +-mono (opened-positive open′) (step-le mode i rows)
  ... | kept ys | kept-size _ strictly = +-mono (strictly open′) (step-le mode i rows)

  -- Eta expansion changes values only.
  set-size : ∀ i w xs → cells-size (set-value i w xs) ≡ cells-size xs
  set-size i w [] = refl
  set-size zero w ((p , v) ∷ xs) = refl
  set-size (suc i) w ((p , v) ∷ xs) = cong (pat-size p +_) (set-size i w xs)

  eta-size : ∀ i w rows → rows-size (eta i w rows) ≡ rows-size rows
  eta-size i w [] = refl
  eta-size i w ((k , xs) ∷ rows) = cong₂+ (set-size i w xs) (eta-size i w rows)
    where
    cong₂+ : ∀ {a b c d} → a ≡ b → c ≡ d → a + c ≡ b + d
    cong₂+ refl refl = refl

  cut-set : ∀ i w xs {pre p v post} → cut i xs ≡ just (pre , (p , v) , post) →
    cut i (set-value i w xs) ≡ just (pre , (p , w) , post)
  cut-set i w [] ()
  cut-set zero w ((p , v) ∷ xs) refl = refl
  cut-set (suc i) w (x ∷ xs) found with cut i xs in at
  cut-set (suc i) w (x ∷ xs) () | nothing
  cut-set (suc i) w (x ∷ xs) refl | just (pre , (p , v) , post) rewrite cut-set i w xs at = refl

  -- The located cell is the one `cut` finds, and it holds a constructor.
  locate-cut : ∀ xs {i x} → locate xs ≡ just (i , x) →
    Σ (List Cell) (λ pre → Σ (List Cell) (λ post → cut i xs ≡ just (pre , x , post)))
  locate-cut [] ()
  locate-cut ((pcon c ps , v) ∷ xs) refl = [] , xs , refl
  locate-cut ((var , v) ∷ xs) found with locate xs in at
  locate-cut ((var , v) ∷ xs) () | nothing
  locate-cut ((var , v) ∷ xs) refl | just (j , y) with locate-cut xs at
  ... | pre , post , cut-at rewrite cut-at = (var , v) ∷ pre , post , refl

  locate-con : ∀ xs {i p v} → locate xs ≡ just (i , (p , v)) → IsCon p
  locate-con [] ()
  locate-con ((pcon c ps , v) ∷ xs) refl = is-con
  locate-con ((var , v) ∷ xs) found with locate xs in at
  locate-con ((var , v) ∷ xs) () | nothing
  locate-con ((var , v) ∷ xs) refl | just (j , (p , w)) = locate-con xs at

  -- With fuel above the measure, evaluation never runs out.
  enough-fuel : ∀ record? mode fuel rows → suc (rows-size rows) ≤ fuel →
    eval record? mode fuel rows ≡ out-of-fuel → ⊥
  enough-fuel record? mode zero rows () out
  enough-fuel record? mode (suc fuel) [] bound ()
  enough-fuel record? mode (suc fuel) ((k , xs) ∷ rows) (s≤s bound) out with locate xs in at
  enough-fuel record? mode (suc fuel) ((k , xs) ∷ rows) (s≤s bound) () | nothing
  ... | just (i , (p , vcon d ws)) with locate-con xs at | locate-cut xs at
  ...   | is-con | pre , post , cut-at =
    enough-fuel record? mode fuel (step mode i ((k , xs) ∷ rows))
      (≤-trans (step-lt mode i k xs rows (opened cut-at)) bound) out
  enough-fuel record? mode (suc fuel) ((k , xs) ∷ rows) (s≤s bound) () | just (i , (var , neutral))
  enough-fuel record? mode (suc fuel) ((k , xs) ∷ rows) (s≤s bound) out | just (i , (pcon c ps , neutral))
    with record? c
  enough-fuel record? mode (suc fuel) ((k , xs) ∷ rows) (s≤s bound) () | just (i , (pcon c ps , neutral)) | false
  ... | true with locate-cut xs at
  ...   | pre , post , cut-at =
    enough-fuel record? mode fuel (step mode i (eta i w ((k , xs) ∷ rows)))
      (≤-trans (step-lt mode i k (set-value i w xs) (eta i w rows) (opened (cut-set i w xs cut-at)))
        (≤-trans (≡-≤ (eta-size i w ((k , xs) ∷ rows))) bound))
      out
    where
    w = vcon c (neutrals ps)

  -- So on closed arguments, fuel one above the measure gives first-match.
  closed-total : ∀ record? mode rows → rows-closed rows ≡ true →
    eval record? mode (suc (rows-size rows)) rows ≡ first-match rows
  closed-total record? mode rows c with closed-first-match record? mode (suc (rows-size rows)) rows c
  ... | inj₁ out with enough-fuel record? mode (suc (rows-size rows)) rows ≤-refl out
  ...   | ()
  closed-total record? mode rows c | inj₂ same = same

  ----------------------------------------------------------------------
  -- A covering split tree leaves no closed value unmatched

  -- Coverage checking compiles the clauses into a split tree and reports a
  -- missing clause when a branch has no rows left. The model below checks a
  -- matrix of patterns against a signature: `ctors T` lists the
  -- constructors of type T with their argument types. A split on the first
  -- column makes one branch per constructor of its type: rows with that
  -- constructor and arity contribute its argument patterns, rows with a
  -- variable contribute one variable per argument, and other rows are
  -- dropped. A branch succeeds when its first row has only variables and
  -- fails when it has no rows. It proves that when the checker succeeds,
  -- every list of closed values of the argument types matches some clause,
  -- so first-match evaluation never reaches a missing case. The model
  -- always splits the first column and uses fuel, so it may reject more than
  -- `clauses.ml` does; rejecting is sound. A type without constructors
  -- splits into no branches, so it needs no clause, as an absurd pattern
  -- says. Absurd pattern syntax, literals, and indices are not modelled;
  -- `Choice` below lets a strategy choose the split column.
  -- This is a specification of coverage, not a refinement proof of
  -- `clauses.ml`.

  module Coverage (ctors : ℕ → List (Σ ℕ (λ _ → List ℕ))) where
    Ctor : Set
    Ctor = Σ ℕ (λ _ → List ℕ)

    data _∈ᶜ_ (x : Ctor) : List Ctor → Set where
      here : ∀ {xs} → x ∈ᶜ (x ∷ xs)
      there : ∀ {y xs} → x ∈ᶜ xs → x ∈ᶜ (y ∷ xs)

    -- Closed values of a type, built from its constructors.
    mutual
      data Typed : Val → ℕ → Set where
        typed : ∀ {T c As args} → (c , As) ∈ᶜ ctors T → AllTyped args As →
          Typed (vcon c args) T

      data AllTyped : List Val → List ℕ → Set where
        [] : AllTyped [] []
        _∷_ : ∀ {v vs T Ts} → Typed v T → AllTyped vs Ts → AllTyped (v ∷ vs) (T ∷ Ts)

    count : ∀ {A : Set} → List A → ℕ
    count [] = 0
    count (_ ∷ xs) = suc (count xs)

    variables : ℕ → List Pat
    variables zero = []
    variables (suc k) = var ∷ variables k

    all-variables : ℕ → List Pat → Bool
    all-variables zero [] = true
    all-variables (suc n) (var ∷ ps) = all-variables n ps
    all-variables _ _ = false

    -- The rows of the branch for constructor c with k arguments.
    specialize : ℕ → ℕ → List (List Pat) → List (List Pat)
    specialize c k [] = []
    specialize c k ([] ∷ rows) = specialize c k rows
    specialize c k ((var ∷ ps) ∷ rows) = (variables k ++ ps) ∷ specialize c k rows
    specialize c k ((pcon d qs ∷ ps) ∷ rows) with (d == c) ∧ (count qs == k)
    ... | true = (qs ++ ps) ∷ specialize c k rows
    ... | false = specialize c k rows

    mutual
      cover : ℕ → List ℕ → List (List Pat) → Bool
      cover zero Ts rows = false
      cover (suc fuel) Ts [] = false
      cover (suc fuel) Ts (row ∷ rows) with all-variables (count Ts) row
      ... | true = true
      ... | false = split fuel Ts (row ∷ rows)

      split : ℕ → List ℕ → List (List Pat) → Bool
      split fuel [] rows = false
      split fuel (T ∷ Ts) rows = branches fuel Ts rows (ctors T)

      branches : ℕ → List ℕ → List (List Pat) → List Ctor → Bool
      branches fuel Ts rows [] = true
      branches fuel Ts rows ((c , As) ∷ cs) =
        cover fuel (As ++ Ts) (specialize c (count As) rows) ∧ branches fuel Ts rows cs

    -- Some row matches the values.
    data Some (vs : List Val) : List (List Pat) → Set where
      now : ∀ {row rows} → matches row vs ≡ true → Some vs (row ∷ rows)
      later : ∀ {row rows} → Some vs rows → Some vs (row ∷ rows)

    ==-sound′ : ∀ m n → (m == n) ≡ true → m ≡ n
    ==-sound′ zero zero p = refl
    ==-sound′ (suc m) (suc n) p = cong suc (==-sound′ m n p)

    suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
    suc-injective refl = refl

    typed-count : ∀ {vs Ts} → AllTyped vs Ts → count vs ≡ count Ts
    typed-count [] = refl
    typed-count (v ∷ vs) = cong suc (typed-count vs)

    typed-++ : ∀ {as bs As Bs} → AllTyped as As → AllTyped bs Bs → AllTyped (as ++ bs) (As ++ Bs)
    typed-++ [] bs = bs
    typed-++ (a ∷ as) bs = a ∷ typed-++ as bs

    matches-++ : ∀ xs ys as bs → count xs ≡ count as →
      matches (xs ++ ys) (as ++ bs) ≡ (matches xs as ∧ matches ys bs)
    matches-++ [] ys [] bs same = refl
    matches-++ (x ∷ xs) ys (a ∷ as) bs same
      rewrite matches-++ xs ys as bs (suc-injective same) =
      sym (∧-assoc (match x a) (matches xs as) (matches ys bs))

    variables-count : ∀ k → count (variables k) ≡ k
    variables-count zero = refl
    variables-count (suc k) = cong suc (variables-count k)

    variables-match : ∀ vs → matches (variables (count vs)) vs ≡ true
    variables-match [] = refl
    variables-match (v ∷ vs) = variables-match vs

    all-variables-match : ∀ n row vs → all-variables n row ≡ true → count vs ≡ n → matches row vs ≡ true
    all-variables-match zero [] [] yes same = refl
    all-variables-match (suc n) (var ∷ ps) (v ∷ vs) yes same =
      all-variables-match n ps vs yes (suc-injective same)
    all-variables-match zero (p ∷ ps) vs () same
    all-variables-match (suc n) [] vs () same
    all-variables-match (suc n) (pcon c qs ∷ ps) vs () same

    -- A matching row of a branch comes from a matching row of the matrix.
    specialize-sound : ∀ c args ws rows →
      Some (args ++ ws) (specialize c (count args) rows) → Some (vcon c args ∷ ws) rows
    specialize-sound c args ws [] ()
    specialize-sound c args ws ([] ∷ rows) found = later (specialize-sound c args ws rows found)
    specialize-sound c args ws ((var ∷ ps) ∷ rows) (now m) =
      now (trans (sym (cong (_∧ matches ps ws) (variables-match args)))
        (trans (sym (matches-++ (variables (count args)) ps args ws (variables-count (count args)))) m))
    specialize-sound c args ws ((var ∷ ps) ∷ rows) (later found) =
      later (specialize-sound c args ws rows found)
    specialize-sound c args ws ((pcon d qs ∷ ps) ∷ rows) found
      with (d == c) ∧ (count qs == count args) in chosen
    specialize-sound c args ws ((pcon d qs ∷ ps) ∷ rows) (now m) | true =
      now (trans (cong (λ b → (b ∧ matches qs args) ∧ matches ps ws)
                   (∧-left {d == c} {count qs == count args} chosen))
            (trans (sym (matches-++ qs ps args ws
                          (==-sound′ (count qs) (count args)
                            (∧-right {d == c} {count qs == count args} chosen))))
              m))
    specialize-sound c args ws ((pcon d qs ∷ ps) ∷ rows) (later found) | true =
      later (specialize-sound c args ws rows found)
    ... | false = later (specialize-sound c args ws rows found)

    branch-at : ∀ fuel Ts rows cs {c As} → branches fuel Ts rows cs ≡ true → (c , As) ∈ᶜ cs →
      cover fuel (As ++ Ts) (specialize c (count As) rows) ≡ true
    branch-at fuel Ts rows ((c , As) ∷ cs) ok here = ∧-left ok
    branch-at fuel Ts rows ((d , Bs) ∷ cs) ok (there member) =
      branch-at fuel Ts rows cs (∧-right {cover fuel (Bs ++ Ts) (specialize d (count Bs) rows)} ok) member

    -- When the checker succeeds, every closed argument list matches a row.
    mutual
      cover-sound : ∀ fuel Ts rows → cover fuel Ts rows ≡ true →
        ∀ vs → AllTyped vs Ts → Some vs rows
      cover-sound zero Ts rows () vs typed-vs
      cover-sound (suc fuel) Ts [] () vs typed-vs
      cover-sound (suc fuel) Ts (row ∷ rows) ok vs typed-vs with all-variables (count Ts) row in every
      ... | true = now (all-variables-match (count Ts) row vs every (typed-count typed-vs))
      ... | false = split-sound fuel Ts (row ∷ rows) ok vs typed-vs

      split-sound : ∀ fuel Ts rows → split fuel Ts rows ≡ true →
        ∀ vs → AllTyped vs Ts → Some vs rows
      split-sound fuel [] rows () vs typed-vs
      split-sound fuel (T ∷ Ts) rows ok (vcon c args ∷ ws) (typed {As = As} member typed-args ∷ typed-ws)
        with cover-sound fuel (As ++ Ts) (specialize c (count As) rows) (branch-at fuel Ts rows (ctors T) ok member)
               (args ++ ws) (typed-++ typed-args typed-ws)
      ... | found rewrite sym (typed-count typed-args) = specialize-sound c args ws rows found

    -- So the first matching clause always exists for typed arguments.
    first-row : List (List Pat) → List Val → Maybe ℕ
    first-row [] vs = nothing
    first-row (row ∷ rows) vs with matches row vs
    ... | true = just zero
    ... | false with first-row rows vs
    ...   | nothing = nothing
    ...   | just k = just (suc k)

    some-first : ∀ vs rows → Some vs rows → Σ ℕ (λ k → first-row rows vs ≡ just k)
    some-first vs (row ∷ rows) (now m) rewrite m = zero , refl
    some-first vs (row ∷ rows) (later found) with matches row vs
    ... | true = zero , refl
    ... | false with first-row rows vs | some-first vs rows found
    ...   | just k | _ = suc k , refl
    ...   | nothing | (_ , ())

    covered-first : ∀ fuel Ts rows → cover fuel Ts rows ≡ true →
      ∀ vs → AllTyped vs Ts → Σ ℕ (λ k → first-row rows vs ≡ just k)
    covered-first fuel Ts rows ok vs typed-vs =
      some-first vs rows (cover-sound fuel Ts rows ok vs typed-vs)

    --------------------------------------------------------------------
    -- Any choice of split column is sound

    -- Agda splits at the leftmost constructor pattern of the first row,
    -- not always at the first column. `Choice pick` lets a strategy choose
    -- the column from the types and rows. The column is moved to the front
    -- of every row, of the values, and of the types (`pull`), and the split
    -- proceeds as before. `cover-at-sound` proves that the checker is sound
    -- for every strategy: the strategy decides only which definitions are
    -- accepted. `leftmost` is the strategy of Agda; the first column is
    -- `pick = 0`, which is `cover` above.
    front : ∀ {A : Set} → A → List A → List A
    front x [] = x ∷ []
    front x (y ∷ ys) = y ∷ x ∷ ys

    -- Move the element at position i to the front; out of range, keep.
    pull : ∀ {A : Set} → ℕ → List A → List A
    pull zero xs = xs
    pull (suc i) [] = []
    pull (suc i) (x ∷ xs) = front x (pull i xs)

    pull-rows : ℕ → List (List Pat) → List (List Pat)
    pull-rows i [] = []
    pull-rows i (row ∷ rows) = pull i row ∷ pull-rows i rows

    count-front : ∀ {A : Set} (x : A) xs → count (front x xs) ≡ suc (count xs)
    count-front x [] = refl
    count-front x (y ∷ ys) = refl

    count-pull : ∀ {A : Set} i (xs : List A) → count (pull i xs) ≡ count xs
    count-pull zero xs = refl
    count-pull (suc i) [] = refl
    count-pull (suc i) (x ∷ xs) =
      trans (count-front x (pull i xs)) (cong suc (count-pull i xs))

    matches-count : ∀ ps vs → matches ps vs ≡ true → count ps ≡ count vs
    matches-count [] [] _ = refl
    matches-count [] (v ∷ vs) ()
    matches-count (p ∷ ps) [] ()
    matches-count (p ∷ ps) (v ∷ vs) m =
      cong suc (matches-count ps vs (∧-right {match p v} m))

    ∧-swap : ∀ a b c → (a ∧ (b ∧ c)) ≡ (b ∧ (a ∧ c))
    ∧-swap true b c = refl
    ∧-swap false true c = refl
    ∧-swap false false c = refl

    matches-front : ∀ p ps v vs → count ps ≡ count vs →
      matches (front p ps) (front v vs) ≡ (match p v ∧ matches ps vs)
    matches-front p [] v [] _ = refl
    matches-front p [] v (w ∷ ws) ()
    matches-front p (q ∷ qs) v [] ()
    matches-front p (q ∷ qs) v (w ∷ ws) _ =
      ∧-swap (match q w) (match p v) (matches qs ws)

    matches-pull : ∀ i ps vs → count ps ≡ count vs →
      matches (pull i ps) (pull i vs) ≡ matches ps vs
    matches-pull zero ps vs _ = refl
    matches-pull (suc i) [] [] _ = refl
    matches-pull (suc i) [] (v ∷ vs) ()
    matches-pull (suc i) (p ∷ ps) [] ()
    matches-pull (suc i) (p ∷ ps) (v ∷ vs) same =
      trans
        (matches-front p (pull i ps) v (pull i vs)
          (trans (count-pull i ps)
            (trans (suc-injective same) (sym (count-pull i vs)))))
        (cong (match p v ∧_) (matches-pull i ps vs (suc-injective same)))

    -- A row that matches the moved values matches the values.
    unpull : ∀ i row vs → matches (pull i row) (pull i vs) ≡ true → matches row vs ≡ true
    unpull i row vs m =
      trans
        (sym (matches-pull i row vs
          (trans (sym (count-pull i row))
            (trans (matches-count (pull i row) (pull i vs) m) (count-pull i vs)))))
        m

    some-unpull : ∀ i vs rows → Some (pull i vs) (pull-rows i rows) → Some vs rows
    some-unpull i vs (row ∷ rows) (now m) = now (unpull i row vs m)
    some-unpull i vs (row ∷ rows) (later found) = later (some-unpull i vs rows found)

    typed-front : ∀ {v vs T Ts} → Typed v T → AllTyped vs Ts →
      AllTyped (front v vs) (front T Ts)
    typed-front v [] = v ∷ []
    typed-front v (w ∷ ws) = w ∷ v ∷ ws

    typed-pull : ∀ i {vs Ts} → AllTyped vs Ts → AllTyped (pull i vs) (pull i Ts)
    typed-pull zero typed-vs = typed-vs
    typed-pull (suc i) [] = []
    typed-pull (suc i) (v ∷ vs) = typed-front v (typed-pull i vs)

    module Choice (pick : List ℕ → List (List Pat) → ℕ) where
      mutual
        cover-at : ℕ → List ℕ → List (List Pat) → Bool
        cover-at zero Ts rows = false
        cover-at (suc fuel) Ts [] = false
        cover-at (suc fuel) Ts (row ∷ rows) with all-variables (count Ts) row
        ... | true = true
        ... | false = split-at fuel (pick Ts (row ∷ rows)) Ts (row ∷ rows)

        split-at : ℕ → ℕ → List ℕ → List (List Pat) → Bool
        split-at fuel i Ts rows = split-front fuel (pull i Ts) (pull-rows i rows)

        split-front : ℕ → List ℕ → List (List Pat) → Bool
        split-front fuel [] rows = false
        split-front fuel (T ∷ Ts) rows = branches-at fuel Ts rows (ctors T)

        branches-at : ℕ → List ℕ → List (List Pat) → List Ctor → Bool
        branches-at fuel Ts rows [] = true
        branches-at fuel Ts rows ((c , As) ∷ cs) =
          cover-at fuel (As ++ Ts) (specialize c (count As) rows) ∧
          branches-at fuel Ts rows cs

      branch-at′ : ∀ fuel Ts rows cs {c As} → branches-at fuel Ts rows cs ≡ true →
        (c , As) ∈ᶜ cs → cover-at fuel (As ++ Ts) (specialize c (count As) rows) ≡ true
      branch-at′ fuel Ts rows ((c , As) ∷ cs) ok here = ∧-left ok
      branch-at′ fuel Ts rows ((d , Bs) ∷ cs) ok (there member) =
        branch-at′ fuel Ts rows cs
          (∧-right {cover-at fuel (Bs ++ Ts) (specialize d (count Bs) rows)} ok) member

      -- Whatever column the strategy picks, an accepted definition leaves
      -- no closed argument list unmatched.
      mutual
        cover-at-sound : ∀ fuel Ts rows → cover-at fuel Ts rows ≡ true →
          ∀ vs → AllTyped vs Ts → Some vs rows
        cover-at-sound zero Ts rows () vs typed-vs
        cover-at-sound (suc fuel) Ts [] () vs typed-vs
        cover-at-sound (suc fuel) Ts (row ∷ rows) ok vs typed-vs
          with all-variables (count Ts) row in every
        ... | true = now (all-variables-match (count Ts) row vs every (typed-count typed-vs))
        ... | false =
          some-unpull (pick Ts (row ∷ rows)) vs (row ∷ rows)
            (split-front-sound fuel (pull (pick Ts (row ∷ rows)) Ts)
              (pull-rows (pick Ts (row ∷ rows)) (row ∷ rows)) ok
              (pull (pick Ts (row ∷ rows)) vs)
              (typed-pull (pick Ts (row ∷ rows)) typed-vs))

        split-front-sound : ∀ fuel Ts rows → split-front fuel Ts rows ≡ true →
          ∀ vs → AllTyped vs Ts → Some vs rows
        split-front-sound fuel [] rows () vs typed-vs
        split-front-sound fuel (T ∷ Ts) rows ok (vcon c args ∷ ws)
          (typed {As = As} member typed-args ∷ typed-ws)
          with cover-at-sound fuel (As ++ Ts) (specialize c (count As) rows)
                 (branch-at′ fuel Ts rows (ctors T) ok member)
                 (args ++ ws) (typed-++ typed-args typed-ws)
        ... | found rewrite sym (typed-count typed-args) =
          specialize-sound c args ws rows found

    -- Agda's strategy: the leftmost constructor pattern of the first row.
    leftmost-pattern : List Pat → ℕ
    leftmost-pattern [] = zero
    leftmost-pattern (var ∷ ps) = suc (leftmost-pattern ps)
    leftmost-pattern (pcon _ _ ∷ ps) = zero

    leftmost : List ℕ → List (List Pat) → ℕ
    leftmost Ts [] = zero
    leftmost Ts (row ∷ rows) = leftmost-pattern row

    open Choice leftmost public using ()
      renaming (cover-at to cover-leftmost; cover-at-sound to cover-leftmost-sound)

  -- Bool is type 0 with constructors 0 and 1. The leftmost strategy
  -- accepts `swap-and` below, which matches on its second argument first,
  -- and rejects a definition that misses a case.
  module ColumnExamples where
    bool : ℕ → List (Σ ℕ (λ _ → List ℕ))
    bool zero = (0 , []) ∷ (1 , []) ∷ []
    bool (suc _) = []

    open Coverage bool using (cover-leftmost)

    -- swap-and x true = x; swap-and x false = false
    swap-and : List (List Pat)
    swap-and = (var ∷ pcon 0 [] ∷ []) ∷ (var ∷ pcon 1 [] ∷ []) ∷ []

    _ : cover-leftmost 4 (0 ∷ 0 ∷ []) swap-and ≡ true
    _ = refl

    -- Only true true.
    partial : List (List Pat)
    partial = (pcon 0 [] ∷ pcon 0 [] ∷ []) ∷ []

    _ : cover-leftmost 4 (0 ∷ 0 ∷ []) partial ≡ false
    _ = refl

------------------------------------------------------------------------
-- A literal split covers through its fallback

-- `split_literal` in `clauses.ml` splits a column of literal patterns into
-- one branch per literal that some row names and a fallback branch. A
-- literal branch takes the rows with that literal and the rows without a
-- literal in the column. The fallback takes only the rows without one,
-- and it is compiled, and must cover, on its own.
--
-- The model has columns of literals, written as numbers, and patterns that
-- are a literal or a variable. It splits the first column. It proves:
--
-- * `cover-sound`: when the checker succeeds, every list of values
--   matches some row. Every value outside the named literals reaches the
--   fallback, and the fallback must cover, so the proof needs no case on
--   the value.
-- * `fresh-unmatched`: if no row has a variable in the first column, a
--   value larger than every named literal matches no row. So a catch-all
--   is required, and `no-fallback-rejected` shows that the checker refuses
--   such a matrix.
--
-- Agda reads a natural-number literal pattern as constructors when
-- NATURAL is bound; this model is for the other literal types, such as
-- strings and characters. Constructor columns, types, and the order of
-- the merged rows are omitted; first-match order matters only for which
-- row is chosen, not for whether one exists. This is a specification of
-- the rule, not a refinement proof of `clauses.ml`.
module LiteralCoverage where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.Nat using (_==_)

  data LPat : Set where
    any : LPat
    lit : ℕ → LPat

  infixr 6 _∧_

  _∧_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ _ = false

  ∧-left : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
  ∧-left {true} _ = refl
  ∧-left {false} ()

  ∧-right : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
  ∧-right {true} p = p
  ∧-right {false} ()

  hit : LPat → ℕ → Bool
  hit any _ = true
  hit (lit n) m = n == m

  hits : List LPat → List ℕ → Bool
  hits [] [] = true
  hits [] (_ ∷ _) = false
  hits (_ ∷ _) [] = false
  hits (p ∷ ps) (v ∷ vs) = hit p v ∧ hits ps vs

  -- Some row matches the values.
  data Hit (vs : List ℕ) : List (List LPat) → Set where
    now : ∀ {row rows} → hits row vs ≡ true → Hit vs (row ∷ rows)
    later : ∀ {row rows} → Hit vs rows → Hit vs (row ∷ rows)

  -- The literals that the first column names.
  named : List (List LPat) → List ℕ
  named [] = []
  named ([] ∷ rows) = named rows
  named ((any ∷ _) ∷ rows) = named rows
  named ((lit n ∷ _) ∷ rows) = n ∷ named rows

  -- The rows of the branch for literal n, without the column.
  select : ℕ → List (List LPat) → List (List LPat)
  select n [] = []
  select n ([] ∷ rows) = select n rows
  select n ((any ∷ ps) ∷ rows) = ps ∷ select n rows
  select n ((lit m ∷ ps) ∷ rows) with m == n
  ... | true = ps ∷ select n rows
  ... | false = select n rows

  -- The rows of the fallback, without the column.
  fallback : List (List LPat) → List (List LPat)
  fallback [] = []
  fallback ([] ∷ rows) = fallback rows
  fallback ((any ∷ ps) ∷ rows) = ps ∷ fallback rows
  fallback ((lit _ ∷ _) ∷ rows) = fallback rows

  all-any : ℕ → List LPat → Bool
  all-any zero [] = true
  all-any (suc n) (any ∷ ps) = all-any n ps
  all-any _ _ = false

  mutual
    cover : ℕ → ℕ → List (List LPat) → Bool
    cover zero n rows = false
    cover (suc fuel) n [] = false
    cover (suc fuel) n (row ∷ rows) with all-any n row
    ... | true = true
    ... | false = split fuel n (row ∷ rows)

    split : ℕ → ℕ → List (List LPat) → Bool
    split fuel zero rows = false
    split fuel (suc n) rows =
      branches fuel n rows (named rows) ∧ cover fuel n (fallback rows)

    branches : ℕ → ℕ → List (List LPat) → List ℕ → Bool
    branches fuel n rows [] = true
    branches fuel n rows (k ∷ ks) =
      cover fuel n (select k rows) ∧ branches fuel n rows ks

  count : List ℕ → ℕ
  count [] = zero
  count (_ ∷ vs) = suc (count vs)

  suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
  suc-injective refl = refl

  all-any-hits : ∀ n row vs → all-any n row ≡ true → count vs ≡ n → hits row vs ≡ true
  all-any-hits zero [] [] _ _ = refl
  all-any-hits zero [] (_ ∷ _) _ ()
  all-any-hits zero (_ ∷ _) _ () _
  all-any-hits (suc n) [] _ () _
  all-any-hits (suc n) (lit _ ∷ _) _ () _
  all-any-hits (suc n) (any ∷ ps) [] _ ()
  all-any-hits (suc n) (any ∷ ps) (v ∷ vs) p same =
    all-any-hits n ps vs p (suc-injective same)

  -- A fallback row matches whatever value the column holds.
  fallback-sound : ∀ v ws rows → Hit ws (fallback rows) → Hit (v ∷ ws) rows
  fallback-sound v ws [] ()
  fallback-sound v ws ([] ∷ rows) found = later (fallback-sound v ws rows found)
  fallback-sound v ws ((any ∷ ps) ∷ rows) (now m) = now m
  fallback-sound v ws ((any ∷ ps) ∷ rows) (later found) =
    later (fallback-sound v ws rows found)
  fallback-sound v ws ((lit _ ∷ _) ∷ rows) found =
    later (fallback-sound v ws rows found)

  mutual
    cover-sound : ∀ fuel n rows → cover fuel n rows ≡ true →
      ∀ vs → count vs ≡ n → Hit vs rows
    cover-sound zero n rows () vs same
    cover-sound (suc fuel) n [] () vs same
    cover-sound (suc fuel) n (row ∷ rows) ok vs same with all-any n row in every
    ... | true = now (all-any-hits n row vs every same)
    ... | false = split-sound fuel n (row ∷ rows) ok vs same

    split-sound : ∀ fuel n rows → split fuel n rows ≡ true →
      ∀ vs → count vs ≡ n → Hit vs rows
    split-sound fuel zero rows () vs same
    split-sound fuel (suc n) rows ok [] ()
    split-sound fuel (suc n) rows ok (v ∷ ws) same =
      fallback-sound v ws rows
        (cover-sound fuel n (fallback rows)
          (∧-right {branches fuel n rows (named rows)} ok) ws (suc-injective same))

  -- Without a variable in the first column, no finite list of literal
  -- rows covers: one more than their sum is named by none of them.
  data Empty : Set where

  sum : List ℕ → ℕ
  sum [] = zero
  sum (n ∷ ns) = n + sum ns

  no-variable : List (List LPat) → Bool
  no-variable [] = true
  no-variable ([] ∷ rows) = no-variable rows
  no-variable ((any ∷ _) ∷ rows) = false
  no-variable ((lit _ ∷ _) ∷ rows) = no-variable rows

  data _≤_ : ℕ → ℕ → Set where
    z≤n : ∀ {n} → zero ≤ n
    s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

  ≤-+ : ∀ m n → m ≤ (m + n)
  ≤-+ zero n = z≤n
  ≤-+ (suc m) n = s≤s (≤-+ m n)

  ≤-shift : ∀ m n k → n ≤ k → n ≤ (m + k)
  ≤-shift zero n k p = p
  ≤-shift (suc m) n k p = ≤-suc (≤-shift m n k p)
    where
      ≤-suc : ∀ {a b} → a ≤ b → a ≤ suc b
      ≤-suc z≤n = z≤n
      ≤-suc (s≤s q) = s≤s (≤-suc q)

  -- A literal at most the bound differs from one more than the bound.
  ≢-above : ∀ m n → m ≤ n → (m == suc n) ≡ false
  ≢-above zero n _ = refl
  ≢-above (suc m) (suc n) (s≤s p) = ≢-above m n p

  -- Row by row: every row names a literal at most `bound` in the first
  -- column, so `suc bound` misses them all.
  data Misses (bound : ℕ) : List (List LPat) → Set where
    done : Misses bound []
    skip-empty : ∀ {rows} → Misses bound rows → Misses bound ([] ∷ rows)
    skip-lit : ∀ {m ps rows} → m ≤ bound → Misses bound rows →
      Misses bound ((lit m ∷ ps) ∷ rows)

  misses-none : ∀ bound ws rows → Misses bound rows → Hit (suc bound ∷ ws) rows → Empty
  misses-none bound ws [] done ()
  misses-none bound ws ([] ∷ rows) (skip-empty rest) (now ())
  misses-none bound ws ([] ∷ rows) (skip-empty rest) (later found) =
    misses-none bound ws rows rest found
  misses-none bound ws ((lit m ∷ ps) ∷ rows) (skip-lit le rest) (now m-hits) =
    clash (≢-above m bound le) m-hits
    where
      clash : ∀ {b} → b ≡ false → (b ∧ hits ps ws) ≡ true → Empty
      clash refl ()
  misses-none bound ws ((lit m ∷ ps) ∷ rows) (skip-lit le rest) (later found) =
    misses-none bound ws rows rest found

  weaken : ∀ {b b′ rows} → (∀ {k} → k ≤ b → k ≤ b′) → Misses b rows → Misses b′ rows
  weaken f done = done
  weaken f (skip-empty r) = skip-empty (weaken f r)
  weaken f (skip-lit le r) = skip-lit (f le) (weaken f r)

  sum-misses : ∀ rows → no-variable rows ≡ true → Misses (sum (named rows)) rows
  sum-misses [] _ = done
  sum-misses ([] ∷ rows) p = skip-empty (sum-misses rows p)
  sum-misses ((any ∷ _) ∷ rows) ()
  sum-misses ((lit m ∷ ps) ∷ rows) p =
    skip-lit (≤-+ m (sum (named rows)))
      (weaken (≤-shift m _ _) (sum-misses rows p))

  fresh-unmatched : ∀ rows ws → no-variable rows ≡ true →
    Hit (suc (sum (named rows)) ∷ ws) rows → Empty
  fresh-unmatched rows ws p =
    misses-none (sum (named rows)) ws rows (sum-misses rows p)

  -- The checker refuses such a matrix: its fallback has no rows.
  fallback-empty : ∀ rows → no-variable rows ≡ true → fallback rows ≡ []
  fallback-empty [] _ = refl
  fallback-empty ([] ∷ rows) p = fallback-empty rows p
  fallback-empty ((any ∷ _) ∷ rows) ()
  fallback-empty ((lit _ ∷ _) ∷ rows) p = fallback-empty rows p

  cover-empty : ∀ fuel n → cover fuel n [] ≡ false
  cover-empty zero n = refl
  cover-empty (suc fuel) n = refl

  ∧-false : ∀ a → (a ∧ false) ≡ false
  ∧-false true = refl
  ∧-false false = refl

  no-fallback-rejected : ∀ fuel n rows → no-variable rows ≡ true →
    split fuel (suc n) rows ≡ false
  no-fallback-rejected fuel n rows p
    rewrite fallback-empty rows p | cover-empty fuel n =
    ∧-false (branches fuel n rows (named rows))

  -- f "a" = …; f "b" = …, written with 1 and 2, is rejected; adding
  -- f _ = … is accepted.
  _ : cover 4 1 ((lit 1 ∷ []) ∷ (lit 2 ∷ []) ∷ []) ≡ false
  _ = refl

  _ : cover 4 1 ((lit 1 ∷ []) ∷ (lit 2 ∷ []) ∷ (any ∷ []) ∷ []) ≡ true
  _ = refl

------------------------------------------------------------------------
-- Constructor and literal columns together, with absurd patterns

-- `Coverage` splits constructor columns and `LiteralCoverage` splits
-- literal columns. A definition usually has both, as in
-- `f true _ = …; f false "a" = …; f false _ = …`, and may have absurd
-- clauses, as in `g (inj₁ ()) ; g (inj₂ n) = n`. This section checks such
-- a matrix in one model. A column has a datatype, split into one branch
-- per constructor, or a literal type, split into one branch per named
-- literal and a fallback. An absurd pattern matches no value and is
-- dropped by every split, and a datatype without constructors splits into
-- no branches. The section proves:
--
-- * `cover-sound`: when the checker succeeds, every list of closed values
--   of the column types matches some row.
-- * `clean-match`: a matching row contains no absurd pattern, so the
--   clause that runs always has a body. An absurd clause is never chosen.
-- * Evaluated examples: the two definitions above are covered. Without
--   its fallback row the first is refused, and so is an absurd pattern at
--   an inhabited type.
--
-- The model splits the first column, runs on fuel, and omits indices,
-- so an absurd pattern is accepted only at a datatype without
-- constructors, not at one whose constructors unification rules out. It
-- does not check that an absurd pattern stands at an empty type; such a
-- row is only dropped, which keeps coverage sound. It is a specification
-- of coverage, not a refinement proof of `clauses.ml`.
module MixedCoverage where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.Nat using (_==_)
  open import Agda.Builtin.Sigma using (Σ; _,_)

  data Ty : Set where
    data-ty : ℕ → Ty
    lit-ty : Ty

  data Pat : Set where
    var : Pat
    pcon : ℕ → List Pat → Pat
    plit : ℕ → Pat
    absurd : Pat

  data Val : Set where
    vcon : ℕ → List Val → Val
    vlit : ℕ → Val

  infixr 6 _∧_

  _∧_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ b = false

  match : Pat → Val → Bool
  matches : List Pat → List Val → Bool

  match var v = true
  match (pcon c ps) (vcon d vs) = (c == d) ∧ matches ps vs
  match (pcon c ps) (vlit _) = false
  match (plit n) (vlit m) = n == m
  match (plit n) (vcon _ _) = false
  match absurd v = false

  matches [] [] = true
  matches [] (v ∷ vs) = false
  matches (p ∷ ps) [] = false
  matches (p ∷ ps) (v ∷ vs) = match p v ∧ matches ps vs

  module Signature (ctors : ℕ → List (Σ ℕ (λ _ → List Ty))) where
    Ctor : Set
    Ctor = Σ ℕ (λ _ → List Ty)

    data _∈ᶜ_ (x : Ctor) : List Ctor → Set where
      here : ∀ {xs} → x ∈ᶜ (x ∷ xs)
      there : ∀ {y xs} → x ∈ᶜ xs → x ∈ᶜ (y ∷ xs)

    -- Closed values of a type.
    data Typed : Val → Ty → Set
    data AllTyped : List Val → List Ty → Set

    data Typed where
      typed-con : ∀ {T c As args} → (c , As) ∈ᶜ ctors T → AllTyped args As →
        Typed (vcon c args) (data-ty T)
      typed-lit : ∀ {n} → Typed (vlit n) lit-ty

    data AllTyped where
      none : AllTyped [] []
      cons : ∀ {v vs T Ts} → Typed v T → AllTyped vs Ts → AllTyped (v ∷ vs) (T ∷ Ts)

    count : ∀ {A : Set} → List A → ℕ
    count [] = 0
    count (_ ∷ xs) = suc (count xs)

    variables : ℕ → List Pat
    variables zero = []
    variables (suc k) = var ∷ variables k

    all-variables : ℕ → List Pat → Bool
    all-variables zero [] = true
    all-variables (suc n) (var ∷ ps) = all-variables n ps
    all-variables _ _ = false

    -- The rows of the branch for constructor c with k arguments.
    specialize : ℕ → ℕ → List (List Pat) → List (List Pat)
    specialize c k [] = []
    specialize c k ([] ∷ rows) = specialize c k rows
    specialize c k ((var ∷ ps) ∷ rows) = (variables k ++ ps) ∷ specialize c k rows
    specialize c k ((pcon d qs ∷ ps) ∷ rows) with (d == c) ∧ (count qs == k)
    ... | true = (qs ++ ps) ∷ specialize c k rows
    ... | false = specialize c k rows
    specialize c k ((plit _ ∷ _) ∷ rows) = specialize c k rows
    specialize c k ((absurd ∷ _) ∷ rows) = specialize c k rows

    -- The literals that the first column names, the rows of the branch for
    -- literal n, and the rows of the fallback.
    named : List (List Pat) → List ℕ
    named [] = []
    named ((plit n ∷ _) ∷ rows) = n ∷ named rows
    named (_ ∷ rows) = named rows

    select : ℕ → List (List Pat) → List (List Pat)
    select n [] = []
    select n ([] ∷ rows) = select n rows
    select n ((var ∷ ps) ∷ rows) = ps ∷ select n rows
    select n ((plit m ∷ ps) ∷ rows) with m == n
    ... | true = ps ∷ select n rows
    ... | false = select n rows
    select n ((pcon _ _ ∷ _) ∷ rows) = select n rows
    select n ((absurd ∷ _) ∷ rows) = select n rows

    fallback : List (List Pat) → List (List Pat)
    fallback [] = []
    fallback ((var ∷ ps) ∷ rows) = ps ∷ fallback rows
    fallback (_ ∷ rows) = fallback rows

    cover : ℕ → List Ty → List (List Pat) → Bool
    split : ℕ → List Ty → List (List Pat) → Bool
    branches : ℕ → List Ty → List (List Pat) → List Ctor → Bool
    literals : ℕ → List Ty → List (List Pat) → List ℕ → Bool

    cover zero Ts rows = false
    cover (suc fuel) Ts [] = false
    cover (suc fuel) Ts (row ∷ rows) with all-variables (count Ts) row
    ... | true = true
    ... | false = split fuel Ts (row ∷ rows)

    split fuel [] rows = false
    split fuel (data-ty T ∷ Ts) rows = branches fuel Ts rows (ctors T)
    split fuel (lit-ty ∷ Ts) rows =
      literals fuel Ts rows (named rows) ∧ cover fuel Ts (fallback rows)

    branches fuel Ts rows [] = true
    branches fuel Ts rows ((c , As) ∷ cs) =
      cover fuel (As ++ Ts) (specialize c (count As) rows) ∧ branches fuel Ts rows cs

    literals fuel Ts rows [] = true
    literals fuel Ts rows (n ∷ ns) = cover fuel Ts (select n rows) ∧ literals fuel Ts rows ns

    -- Facts about booleans, lists, and matching.
    ∧-left : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
    ∧-left {true} _ = refl
    ∧-left {false} ()

    ∧-right : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
    ∧-right {true} p = p
    ∧-right {false} ()

    ∧-assoc : ∀ a b c → ((a ∧ b) ∧ c) ≡ (a ∧ (b ∧ c))
    ∧-assoc true b c = refl
    ∧-assoc false b c = refl

    cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
    cong f refl = refl

    sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
    sym refl = refl

    trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
    trans refl q = q

    suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n
    suc-injective refl = refl

    ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
    ==-sound zero zero _ = refl
    ==-sound (suc m) (suc n) p = cong suc (==-sound m n p)

    typed-count : ∀ {vs Ts} → AllTyped vs Ts → count vs ≡ count Ts
    typed-count none = refl
    typed-count (cons _ vs) = cong suc (typed-count vs)

    typed-++ : ∀ {as bs As Bs} → AllTyped as As → AllTyped bs Bs →
      AllTyped (as ++ bs) (As ++ Bs)
    typed-++ none bs = bs
    typed-++ (cons a as) bs = cons a (typed-++ as bs)

    matches-++ : ∀ xs ys as bs → count xs ≡ count as →
      matches (xs ++ ys) (as ++ bs) ≡ (matches xs as ∧ matches ys bs)
    matches-++ [] ys [] bs same = refl
    matches-++ (x ∷ xs) ys (a ∷ as) bs same
      rewrite matches-++ xs ys as bs (suc-injective same) =
      sym (∧-assoc (match x a) (matches xs as) (matches ys bs))

    variables-count : ∀ k → count (variables k) ≡ k
    variables-count zero = refl
    variables-count (suc k) = cong suc (variables-count k)

    variables-match : ∀ vs → matches (variables (count vs)) vs ≡ true
    variables-match [] = refl
    variables-match (v ∷ vs) = variables-match vs

    all-variables-match : ∀ n row vs → all-variables n row ≡ true → count vs ≡ n →
      matches row vs ≡ true
    all-variables-match zero [] [] yes same = refl
    all-variables-match (suc n) (var ∷ ps) (v ∷ vs) yes same =
      all-variables-match n ps vs yes (suc-injective same)
    all-variables-match zero [] (_ ∷ _) _ ()
    all-variables-match zero (p ∷ ps) vs () same
    all-variables-match (suc n) [] vs () same
    all-variables-match (suc n) (var ∷ ps) [] _ ()
    all-variables-match (suc n) (pcon c qs ∷ ps) vs () same
    all-variables-match (suc n) (plit _ ∷ ps) vs () same
    all-variables-match (suc n) (absurd ∷ ps) vs () same

    -- Some row matches the values.
    data Some (vs : List Val) : List (List Pat) → Set where
      now : ∀ {row rows} → matches row vs ≡ true → Some vs (row ∷ rows)
      later : ∀ {row rows} → Some vs rows → Some vs (row ∷ rows)

    -- A matching row of a constructor branch comes from a matching row.
    specialize-sound : ∀ c args ws rows →
      Some (args ++ ws) (specialize c (count args) rows) → Some (vcon c args ∷ ws) rows
    specialize-sound c args ws [] ()
    specialize-sound c args ws ([] ∷ rows) found =
      later (specialize-sound c args ws rows found)
    specialize-sound c args ws ((var ∷ ps) ∷ rows) (now m) =
      now (trans (sym (cong (_∧ matches ps ws) (variables-match args)))
        (trans (sym (matches-++ (variables (count args)) ps args ws
          (variables-count (count args)))) m))
    specialize-sound c args ws ((var ∷ ps) ∷ rows) (later found) =
      later (specialize-sound c args ws rows found)
    specialize-sound c args ws ((pcon d qs ∷ ps) ∷ rows) found
      with (d == c) ∧ (count qs == count args) in chosen
    specialize-sound c args ws ((pcon d qs ∷ ps) ∷ rows) (now m) | true =
      now (trans (cong (λ b → (b ∧ matches qs args) ∧ matches ps ws)
                   (∧-left {d == c} {count qs == count args} chosen))
            (trans (sym (matches-++ qs ps args ws
                          (==-sound (count qs) (count args)
                            (∧-right {d == c} {count qs == count args} chosen))))
              m))
    specialize-sound c args ws ((pcon d qs ∷ ps) ∷ rows) (later found) | true =
      later (specialize-sound c args ws rows found)
    ... | false = later (specialize-sound c args ws rows found)
    specialize-sound c args ws ((plit _ ∷ _) ∷ rows) found =
      later (specialize-sound c args ws rows found)
    specialize-sound c args ws ((absurd ∷ _) ∷ rows) found =
      later (specialize-sound c args ws rows found)

    -- A fallback row matches whatever literal the column holds.
    fallback-sound : ∀ v ws rows → Some ws (fallback rows) → Some (v ∷ ws) rows
    fallback-sound v ws [] ()
    fallback-sound v ws ([] ∷ rows) found = later (fallback-sound v ws rows found)
    fallback-sound v ws ((var ∷ ps) ∷ rows) (now m) = now m
    fallback-sound v ws ((var ∷ ps) ∷ rows) (later found) =
      later (fallback-sound v ws rows found)
    fallback-sound v ws ((pcon _ _ ∷ _) ∷ rows) found = later (fallback-sound v ws rows found)
    fallback-sound v ws ((plit _ ∷ _) ∷ rows) found = later (fallback-sound v ws rows found)
    fallback-sound v ws ((absurd ∷ _) ∷ rows) found = later (fallback-sound v ws rows found)

    branch-at : ∀ fuel Ts rows cs {c As} → branches fuel Ts rows cs ≡ true →
      (c , As) ∈ᶜ cs → cover fuel (As ++ Ts) (specialize c (count As) rows) ≡ true
    branch-at fuel Ts rows ((c , As) ∷ cs) ok here = ∧-left ok
    branch-at fuel Ts rows ((d , Bs) ∷ cs) ok (there member) =
      branch-at fuel Ts rows cs
        (∧-right {cover fuel (Bs ++ Ts) (specialize d (count Bs) rows)} ok) member

    -- When the checker succeeds, every closed argument list matches a row.
    cover-sound : ∀ fuel Ts rows → cover fuel Ts rows ≡ true →
      ∀ vs → AllTyped vs Ts → Some vs rows
    split-sound : ∀ fuel Ts rows → split fuel Ts rows ≡ true →
      ∀ vs → AllTyped vs Ts → Some vs rows

    cover-sound zero Ts rows () vs typed-vs
    cover-sound (suc fuel) Ts [] () vs typed-vs
    cover-sound (suc fuel) Ts (row ∷ rows) ok vs typed-vs
      with all-variables (count Ts) row in every
    ... | true = now (all-variables-match (count Ts) row vs every (typed-count typed-vs))
    ... | false = split-sound fuel Ts (row ∷ rows) ok vs typed-vs

    split-sound fuel [] rows () vs typed-vs
    split-sound fuel (data-ty T ∷ Ts) rows ok (vcon c args ∷ ws)
      (cons (typed-con {As = As} member typed-args) typed-ws)
      with cover-sound fuel (As ++ Ts) (specialize c (count As) rows)
             (branch-at fuel Ts rows (ctors T) ok member)
             (args ++ ws) (typed-++ typed-args typed-ws)
    ... | found rewrite sym (typed-count typed-args) = specialize-sound c args ws rows found
    split-sound fuel (lit-ty ∷ Ts) rows ok (v ∷ ws) (cons _ typed-ws) =
      fallback-sound v ws rows
        (cover-sound fuel Ts (fallback rows)
          (∧-right {literals fuel Ts rows (named rows)} ok) ws typed-ws)

  -- A matching row has no absurd pattern: absurd matches nothing.
  clean : Pat → Bool
  cleans : List Pat → Bool

  clean var = true
  clean (pcon c ps) = cleans ps
  clean (plit _) = true
  clean absurd = false

  cleans [] = true
  cleans (p ∷ ps) = clean p ∧ cleans ps

  ∧-both : ∀ {a b} → (a ∧ b) ≡ true → Σ (a ≡ true) (λ _ → b ≡ true)
  ∧-both {true} p = refl , p
  ∧-both {false} ()

  ∧-intro : ∀ {a b} → a ≡ true → b ≡ true → (a ∧ b) ≡ true
  ∧-intro refl refl = refl

  clean-match : ∀ p v → match p v ≡ true → clean p ≡ true
  cleans-matches : ∀ ps vs → matches ps vs ≡ true → cleans ps ≡ true

  clean-match var v _ = refl
  clean-match (pcon c ps) (vcon d vs) m with ∧-both {c == d} m
  ... | _ , rest = cleans-matches ps vs rest
  clean-match (pcon c ps) (vlit _) ()
  clean-match (plit n) _ _ = refl
  clean-match absurd v ()

  cleans-matches [] [] _ = refl
  cleans-matches [] (_ ∷ _) ()
  cleans-matches (p ∷ ps) [] ()
  cleans-matches (p ∷ ps) (v ∷ vs) m with ∧-both {match p v} m
  ... | first , rest = ∧-intro (clean-match p v first) (cleans-matches ps vs rest)

-- Booleans (0), sums of ℕ-like literals (1), and the empty type (2).
module MixedExamples where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Agda.Builtin.Sigma using (Σ; _,_)
  open MixedCoverage using (Ty; data-ty; lit-ty; var; pcon; plit; absurd; module Signature)

  sig : ℕ → List (Σ ℕ (λ _ → List Ty))
  sig zero = (0 , []) ∷ (1 , []) ∷ []
  sig (suc zero) = (0 , data-ty 2 ∷ []) ∷ (1 , lit-ty ∷ []) ∷ []
  sig (suc (suc _)) = []

  open Signature sig using (cover)

  -- f true _ = …; f false "a" = …; f false _ = …, with "a" written 7.
  _ : cover 8 (data-ty 0 ∷ lit-ty ∷ [])
        ((pcon 0 [] ∷ var ∷ []) ∷ (pcon 1 [] ∷ plit 7 ∷ []) ∷ (pcon 1 [] ∷ var ∷ []) ∷ [])
      ≡ true
  _ = refl

  -- Without the last row the literal column has no fallback.
  _ : cover 8 (data-ty 0 ∷ lit-ty ∷ [])
        ((pcon 0 [] ∷ var ∷ []) ∷ (pcon 1 [] ∷ plit 7 ∷ []) ∷ [])
      ≡ false
  _ = refl

  -- g (inj₁ ()); g (inj₂ s) = …: the empty type splits into no branches.
  _ : cover 8 (data-ty 1 ∷ [])
        ((pcon 0 (absurd ∷ []) ∷ []) ∷ (pcon 1 (var ∷ []) ∷ []) ∷ [])
      ≡ true
  _ = refl

  -- An absurd pattern at a Bool column covers nothing.
  _ : cover 8 (data-ty 0 ∷ []) ((absurd ∷ []) ∷ []) ≡ false
  _ = refl
