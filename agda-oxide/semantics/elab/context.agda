{-# OPTIONS --safe --without-K #-}

module context where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

private
  variable
    A : Set

-- A context is a list of slots. Matching on a variable does not rewrite the
-- terms that mention it: it gives the variable's slot a definition.

size : List A → ℕ
size [] = 0
size (_ ∷ xs) = suc (size xs)

infix 5 _⟨_⟩

_⟨_⟩ : List A → ℕ → Maybe A
[] ⟨ i ⟩ = nothing
(x ∷ xs) ⟨ zero ⟩ = just x
(x ∷ xs) ⟨ suc i ⟩ = xs ⟨ i ⟩

-- Give slot i the definition v.
_[_≔_] : List A → ℕ → A → List A
[] [ i ≔ v ] = []
(x ∷ xs) [ zero ≔ v ] = v ∷ xs
(x ∷ xs) [ suc i ≔ v ] = x ∷ xs [ i ≔ v ]

-- Refinement never adds or removes a slot, so the layout that case trees
-- rely on is unchanged.
size-≔ : ∀ (Γ : List A) i v → size (Γ [ i ≔ v ]) ≡ size Γ
size-≔ [] i v = refl
size-≔ (x ∷ Γ) zero v = refl
size-≔ (x ∷ Γ) (suc i) v rewrite size-≔ Γ i v = refl

-- The refined slot has its definition …
defined : ∀ (Γ : List A) i v x → Γ ⟨ i ⟩ ≡ just x → Γ [ i ≔ v ] ⟨ i ⟩ ≡ just v
defined (x ∷ Γ) zero v y p = refl
defined (x ∷ Γ) (suc i) v y p = defined Γ i v y p

data _≢ⁿ_ : ℕ → ℕ → Set where
  z≢s : ∀ {n} → zero ≢ⁿ suc n
  s≢z : ∀ {n} → suc n ≢ⁿ zero
  s≢s : ∀ {m n} → m ≢ⁿ n → suc m ≢ⁿ suc n

-- … and every other slot is untouched.
frame : ∀ (Γ : List A) i j v → i ≢ⁿ j → Γ [ i ≔ v ] ⟨ j ⟩ ≡ Γ ⟨ j ⟩
frame [] i j v i≢j = refl
frame (x ∷ Γ) zero (suc j) v z≢s = refl
frame (x ∷ Γ) (suc i) zero v s≢z = refl
frame (x ∷ Γ) (suc i) (suc j) v (s≢s i≢j) = frame Γ i j v i≢j

-- A second refinement of the same slot replaces the first.
≔-idem : ∀ (Γ : List A) i v w → Γ [ i ≔ v ] [ i ≔ w ] ≡ Γ [ i ≔ w ]
≔-idem [] i v w = refl
≔-idem (x ∷ Γ) zero v w = refl
≔-idem (x ∷ Γ) (suc i) v w rewrite ≔-idem Γ i v w = refl

-- Refining a slot outside the context changes nothing.
≔-beyond : ∀ (Γ : List A) v → Γ [ size Γ ≔ v ] ≡ Γ
≔-beyond [] v = refl
≔-beyond (x ∷ Γ) v rewrite ≔-beyond Γ v = refl

-- Re-evaluation of the values that mention a refined slot is not modeled;
-- the executable cases check it against the kernel.

------------------------------------------------------------------------
-- Name lookup: linear scan and level index agree

-- `lookup` scans `names`, innermost first, for small contexts. From level 32
-- it consults `name_indices`, a persistent map from each name to the level
-- of its latest binding, built by adding the names from the outermost
-- level upward, and converts the level to an index as level - 1 - slot.
-- The model takes the map as a function and proves that both paths return
-- the innermost binding. It does not model `Scope.Names` itself, the
-- threshold at which the index starts, or the rebuild in `with_names`.

open import Agda.Builtin.Nat using (_==_; _-_)
open import Agda.Builtin.Bool using (Bool; true; false)

Name : Set
Name = List ℕ

_∧_ : Bool → Bool → Bool
true ∧ right = right
false ∧ right = false

same : Name → Name → Bool
same [] [] = true
same [] (b ∷ bs) = false
same (a ∷ as) [] = false
same (a ∷ as) (b ∷ bs) = (a == b) ∧ same as bs

mapMaybe : ∀ {B C : Set} → (B → C) → Maybe B → Maybe C
mapMaybe f nothing = nothing
mapMaybe f (just value) = just (f value)

cong : ∀ {B C : Set} (f : B → C) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

-- `local`: the index of the first equal name.
local : Name → List Name → Maybe ℕ
local name [] = nothing
local name (candidate ∷ rest) with same name candidate
... | true = just 0
... | false = mapMaybe suc (local name rest)

-- `push_name`: the newest name is added at the current level and replaces
-- any earlier binding of the same name.
index : List Name → Name → Maybe ℕ
index [] name = nothing
index (newest ∷ older) name with same name newest
... | true = just (size older)
... | false = index older name

-- Level to index conversion of the indexed path.
indexed : List Name → Name → Maybe ℕ
indexed names name = mapMaybe (λ slot → size names - 1 - slot) (index names name)

infix 4 _<_
data _<_ : ℕ → ℕ → Set where
  z<s : ∀ {n} → zero < suc n
  s<s : ∀ {m n} → m < n → suc m < suc n

<-step : ∀ {m n} → m < n → m < suc n
<-step z<s = z<s
<-step (s<s below) = s<s (<-step below)

<-self : ∀ n → n < suc n
<-self zero = z<s
<-self (suc n) = s<s (<-self n)

-- Every level in the index lies below the current level.
index-bounded : ∀ names name {slot} → index names name ≡ just slot →
  slot < size names
index-bounded (newest ∷ older) name found with same name newest
index-bounded (newest ∷ older) name refl | true = <-self (size older)
... | false = <-step (index-bounded older name found)

-- One more binding outside the slot adds one to its index.
∸-below : ∀ {slot level} → slot < level → level - slot ≡ suc (level - suc slot)
∸-below {zero} {suc level} z<s = refl
∸-below {suc slot} {suc level} (s<s below) = ∸-below below

∸-pred : ∀ level slot → level - 1 - slot ≡ level - suc slot
∸-pred zero zero = refl
∸-pred zero (suc slot) = refl
∸-pred (suc level) slot = refl

∸-suc : ∀ {slot level} → slot < level →
  suc level - 1 - slot ≡ suc (level - 1 - slot)
∸-suc {slot} {level} below =
  trans′ (∸-below below) (cong suc (sym′ (∸-pred level slot)))
  where
  sym′ : ∀ {x y : ℕ} → x ≡ y → y ≡ x
  sym′ refl = refl
  trans′ : ∀ {x y z : ℕ} → x ≡ y → y ≡ z → x ≡ z
  trans′ refl equal = equal

trans : ∀ {B : Set} {x y z : B} → x ≡ y → y ≡ z → x ≡ z
trans refl equal = equal

outer-step : ∀ older name →
  mapMaybe (λ slot → suc (size older) - 1 - slot) (index older name) ≡
  mapMaybe suc (mapMaybe (λ slot → size older - 1 - slot) (index older name))
outer-step older name with index older name in found
... | nothing = refl
... | just slot = cong just (∸-suc (index-bounded older name found))

zero-gap : ∀ level → suc level - 1 - level ≡ 0
zero-gap zero = refl
zero-gap (suc level) = zero-gap level

-- Both lookups return the innermost binding of the name.
indexed-local : ∀ names name → indexed names name ≡ local name names
indexed-local [] name = refl
indexed-local (newest ∷ older) name with same name newest
... | true = cong just (zero-gap (size older))
... | false =
  trans (outer-step older name) (cong (mapMaybe suc) (indexed-local older name))

_ : indexed ((120 ∷ []) ∷ (121 ∷ []) ∷ (120 ∷ []) ∷ []) (120 ∷ []) ≡ just 0
_ = refl

_ : indexed ((121 ∷ []) ∷ (120 ∷ []) ∷ (120 ∷ []) ∷ []) (120 ∷ []) ≡ just 1
_ = refl

------------------------------------------------------------------------
-- The index starts at the threshold and survives `with_names`

-- `push_name` keeps no index below `index_threshold` (32). When the level
-- reaches it, the index is built by folding over `List.rev names`, oldest
-- first, and from then on each binding adds its name. `with_names` drops
-- the index below the threshold and otherwise replays `push_name` over the
-- new names from level 0. The model takes the threshold as any positive
-- number, the persistent map as a function from names to levels, and the
-- folds as left folds over the reversed list, and proves that the indices
-- stay valid, so `lookup` agrees with the scan after every `bind`,
-- `define`, and `with_names`. That `with_names` receives as many names as
-- the context has levels is assumed, as `hide` maintains. `Scope.Names`
-- itself, the other context fields, and `truncate` are not modelled.

Index : Set
Index = Name → Maybe ℕ

choose : {B : Set} → Bool → B → B → B
choose true yes no = yes
choose false yes no = no

-- `Scope.Names.add name level index`.
add : Name → ℕ → Index → Index
add name level ix other = choose (same other name) (just level) (ix other)

-- `Scope.no_names ()`.
empty-index : Index
empty-index name = nothing

foldl : {S B : Set} → (S → B → S) → S → List B → S
foldl step state [] = state
foldl step state (x ∷ xs) = foldl step (step state x) xs

infixl 5 _ʳ++_
_ʳ++_ : List A → List A → List A
[] ʳ++ ys = ys
(x ∷ xs) ʳ++ ys = xs ʳ++ (x ∷ ys)

reverse : List A → List A
reverse xs = xs ʳ++ []

sym : ∀ {B : Set} {x y : B} → x ≡ y → y ≡ x
sym refl = refl

-- A left fold over `List.rev (newest ∷ older)` ends with the newest.
foldl-ʳ++ : {S B : Set} (step : S → B → S) → ∀ state (xs ys : List B) →
  foldl step state (xs ʳ++ ys) ≡ foldl step (foldl step state (reverse xs)) ys
foldl-ʳ++ step state [] ys = refl
foldl-ʳ++ step state (x ∷ xs) ys =
  trans (foldl-ʳ++ step state xs (x ∷ ys))
    (cong (λ before → foldl step before ys)
      (sym (foldl-ʳ++ step state xs (x ∷ []))))

foldl-reverse : {S B : Set} (step : S → B → S) → ∀ state newest (older : List B) →
  foldl step state (reverse (newest ∷ older)) ≡
  step (foldl step state (reverse older)) newest
foldl-reverse step state newest older = foldl-ʳ++ step state older (newest ∷ [])

subst : {B : Set} (P : B → Set) {x y : B} → x ≡ y → P x → P y
subst P refl holds = holds

infixr 4 _,_
data _×_ (B C : Set) : Set where
  _,_ : B → C → B × C

-- The fold that builds the first index: the slot counter and the map.
data Built : Set where
  built : ℕ → Index → Built

build-step : Built → Name → Built
build-step (built slot ix) name = built (suc slot) (add name slot ix)

build : List Name → Index
build names with foldl build-step (built 0 empty-index) (reverse names)
... | built slot ix = ix

Agrees : List Name → Index → Set
Agrees names ix = ∀ other → ix other ≡ index names other

add-agrees : ∀ names name ix → Agrees names ix →
  Agrees (name ∷ names) (add name (size names) ix)
add-agrees names name ix agrees other with same other name
... | true = refl
... | false = agrees other

BuiltFor : List Name → Built → Set
BuiltFor names (built slot ix) = (slot ≡ size names) × Agrees names ix

built-step : ∀ names name state → BuiltFor names state →
  BuiltFor (name ∷ names) (build-step state name)
built-step names name (built .(size names) ix) (refl , agrees) =
  refl , add-agrees names name ix agrees

built-for : ∀ names →
  BuiltFor names (foldl build-step (built 0 empty-index) (reverse names))
built-for [] = refl , λ other → refl
built-for (name ∷ names) =
  subst (BuiltFor (name ∷ names))
    (sym (foldl-reverse build-step (built 0 empty-index) name names))
    (built-step names name _ (built-for names))

build-agrees : ∀ names → Agrees names (build names)
build-agrees names
  with foldl build-step (built 0 empty-index) (reverse names) | built-for names
... | built slot ix | sized , agrees = agrees

-- `push_name level name names indices` with threshold `limit`.
push : (limit level : ℕ) → Name → List Name → List Index → List Index
push limit level name names (ix ∷ rest) = add name level ix ∷ ix ∷ rest
push limit level name names [] =
  choose (suc level == limit) (add name level (build names) ∷ []) []

infix 4 _≤_
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

-- No index below the threshold; from it on, an index that agrees with
-- the model of the names.
data Valid (limit : ℕ) (names : List Name) : List Index → Set where
  small : size names < limit → Valid limit names []
  large : ∀ {ix rest} → limit ≤ size names → Agrees names ix →
    Valid limit names (ix ∷ rest)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s below) = s≤s (≤-step below)

==-≤ : ∀ m n → (m == n) ≡ true → n ≤ m
==-≤ zero zero same = z≤n
==-≤ (suc m) (suc n) same = s≤s (==-≤ m n same)

-- Below the threshold and not at it, the next level is still below it.
<-next : ∀ {m n} → m < n → (suc m == n) ≡ false → suc m < n
<-next {zero} {suc zero} z<s ()
<-next {zero} {suc (suc n)} z<s different = s<s z<s
<-next {suc m} {suc n} (s<s below) different = s<s (<-next below different)

push-valid : ∀ limit names name previous indices →
  Valid limit names indices → (size names < limit → previous ≡ names) →
  Valid limit (name ∷ names) (push limit (size names) name previous indices)
push-valid limit names name previous (ix ∷ rest) (large at agrees) same =
  large (≤-step at) (add-agrees names name ix agrees)
push-valid limit names name previous [] (small below) same
  with suc (size names) == limit in reached
... | true =
  large (==-≤ (suc (size names)) limit reached)
    (subst (λ older → Agrees (name ∷ names) (add name (size names) (build older)))
      (sym (same below))
      (add-agrees names name (build names) (build-agrees names)))
... | false = small (<-next below reached)

-- `lookup`: the scan without an index, the index otherwise.
lookup : List Name → List Index → Name → Maybe ℕ
lookup names [] name = local name names
lookup names (ix ∷ rest) name =
  mapMaybe (λ slot → size names - 1 - slot) (ix name)

lookup-valid : ∀ limit names indices name → Valid limit names indices →
  lookup names indices name ≡ local name names
lookup-valid limit names [] name (small below) = refl
lookup-valid limit names (ix ∷ rest) name (large at agrees) =
  trans (cong (mapMaybe (λ slot → size names - 1 - slot)) (agrees name))
    (indexed-local names name)

-- `bind` and `define` push the new name with the old names, so the index
-- stays valid and lookups keep agreeing with the scan.
bind-valid : ∀ limit names name indices → Valid limit names indices →
  Valid limit (name ∷ names) (push limit (size names) name names indices)
bind-valid limit names name indices valid =
  push-valid limit names name names indices valid (λ below → refl)

-- `with_names` replays the names from level 0. `previous` keeps the names
-- only while the level is below the threshold.
data Replay : Set where
  replay : (level : ℕ) (previous : List Name) (indices : List Index) → Replay

open import Agda.Builtin.Nat using () renaming (_<_ to _<ᵇ_)

replay-step : ℕ → Replay → Name → Replay
replay-step limit (replay level previous indices) name =
  replay (suc level)
    (choose {List Name} (suc level <ᵇ limit) (name ∷ previous) [])
    (push limit level name previous indices)

Replayed : ℕ → List Name → Replay → Set
Replayed limit names (replay level previous indices) =
  (level ≡ size names) × ((size names < limit → previous ≡ names) ×
    Valid limit names indices)

data ⊥ : Set where

⊥-elim : {B : Set} → ⊥ → B
⊥-elim ()

<ᵇ-false : ∀ m n → (m <ᵇ n) ≡ false → m < n → ⊥
<ᵇ-false zero (suc n) () z<s
<ᵇ-false (suc m) (suc n) refuted (s<s below) = <ᵇ-false m n refuted below

kept : ∀ limit names name previous → (size names < limit → previous ≡ names) →
  (size (name ∷ names) < limit →
    choose {List Name} (suc (size names) <ᵇ limit) (name ∷ previous) [] ≡
      name ∷ names)
kept limit names name previous same below
  with suc (size names) <ᵇ limit in fits
... | true = cong (name ∷_) (same (<-pred below))
  where
  <-pred : ∀ {m n} → suc m < n → m < n
  <-pred (s<s below) = <-step below
... | false =
  ⊥-elim {[] ≡ name ∷ names} (<ᵇ-false (suc (size names)) limit fits below)

replayed-step : ∀ limit names name state → Replayed limit names state →
  Replayed limit (name ∷ names) (replay-step limit state name)
replayed-step limit names name (replay .(size names) previous indices)
  (refl , same , valid) =
  refl , kept limit names name previous same ,
    push-valid limit names name previous indices valid same

replayed : ∀ limit → 0 < limit → ∀ names →
  Replayed limit names (foldl (replay-step limit) (replay 0 [] []) (reverse names))
replayed limit positive [] = refl , (λ below → refl) , small positive
replayed limit positive (name ∷ names) =
  subst (Replayed limit (name ∷ names))
    (sym (foldl-reverse (replay-step limit) (replay 0 [] []) name names))
    (replayed-step limit names name _ (replayed limit positive names))

-- The indices `with_names` installs for names at a context of their size.
renamed : ℕ → List Name → List Index
renamed limit names with size names <ᵇ limit
... | true = []
... | false with foldl (replay-step limit) (replay 0 [] []) (reverse names)
...   | replay level previous indices = indices

<ᵇ-true : ∀ m n → (m <ᵇ n) ≡ true → m < n
<ᵇ-true zero (suc n) holds = z<s
<ᵇ-true (suc m) (suc n) holds = s<s (<ᵇ-true m n holds)

renamed-valid : ∀ limit → 0 < limit → ∀ names →
  Valid limit names (renamed limit names)
renamed-valid limit positive names with size names <ᵇ limit in below
... | true = small (<ᵇ-true (size names) limit below)
... | false
  with foldl (replay-step limit) (replay 0 [] []) (reverse names)
     | replayed limit positive names
...   | replay level previous indices | sized , same , valid = valid

-- So after `with_names`, as after `bind`, lookups agree with the scan.
renamed-lookup : ∀ limit → 0 < limit → ∀ names name →
  lookup names (renamed limit names) name ≡ local name names
renamed-lookup limit positive names name =
  lookup-valid limit names (renamed limit names) name
    (renamed-valid limit positive names)

------------------------------------------------------------------------
-- Metavariable arguments
--
-- `meta_term` applies a metavariable to the accessible slots, oldest
-- first, and skips slots that hold a definition. The variable of an
-- explicit non-dependent arrow A → B is bound with `~accessible:false`:
-- upstream checks B outside that binder, so nothing in B may refer to it.
-- An unknown in B then takes the same arguments as one outside the arrow.

data Slot : Set where
  bound unnamed definition : Slot

arguments : List Slot → ℕ
arguments [] = 0
arguments (bound ∷ Γ) = suc (arguments Γ)
arguments (unnamed ∷ Γ) = arguments Γ
arguments (definition ∷ Γ) = arguments Γ

arrow-codomain-arguments : ∀ Γ → arguments (unnamed ∷ Γ) ≡ arguments Γ
arrow-codomain-arguments Γ = refl

-- A refined pair carries no independent value for its second field.
-- With the local function and its argument in scope, the first projection
-- suffices to rebuild the pair and infer the type of the computed point.
module PointRefinement where
  record Pointed : Set₁ where
    constructor pack
    field Carrier : Set
          point : Carrier
  open Pointed using (Carrier; point)

  rebuild : {X Y : Pointed} (f : Carrier X → Carrier Y) →
            f (point X) ≡ point Y → pack (Carrier Y) (f (point X)) ≡ Y
  rebuild f refl = refl

  at-point : {T : Set} (x : T) → x ≡ x
  at-point x = refl

  inferred : {X Y : Pointed} (f : Carrier X → Carrier Y) →
             f (point X) ≡ point Y → point Y ≡ point Y
  inferred {X} f refl = at-point (f (point X))

-- Matching the second field on a constructor leaves the first field
-- free. The split supplies the constructor arguments for reconstruction.
module RightRefinement where
  open import Agda.Builtin.Sigma using (Σ; fst; snd) renaming (_,_ to pair)

  empty : ∀ {A : Set} (v : Σ A (λ _ → List ℕ)) →
          snd v ≡ [] → pair (fst v) [] ≡ v
  empty v refl = refl

  cons : ∀ {A : Set} (v : Σ A (λ _ → List ℕ)) x xs →
         snd v ≡ x ∷ xs → pair (fst v) (x ∷ xs) ≡ v
  cons v x xs refl = refl

-- A local application determines the first projection. The second
-- projection is enough to reconstruct the pair at the refined index.
module ApplicationRefinement where
  open import Agda.Builtin.Sigma using (Σ; fst; snd) renaming (_,_ to pair)

  rebuild : ∀ {X Y : Set} {B : Y → Set} (v : Σ Y B) (f : X → Y) x →
            fst v ≡ f x → Σ (B (f x)) (λ p → v ≡ pair (f x) p)
  rebuild v f x refl = pair (snd v) refl

-- A list constructor fixes the first projection of a dependent pair.
-- Its fields are in scope after the split, so the second projection
-- suffices to recover the original pair even for a dependent witness.
module ListRefinement where
  open import Agda.Builtin.Sigma using (Σ; fst; snd) renaming (_,_ to pair)

  rebuild : ∀ {B : List ℕ → Set} (v : Σ (List ℕ) B) x xs →
            fst v ≡ x ∷ xs → Σ (B (x ∷ xs)) (λ p → v ≡ pair (x ∷ xs) p)
  rebuild v x xs refl = pair (snd v) refl

  data Has : List ℕ → Set where
    head : ∀ {x xs} → Has (x ∷ xs)

  length-refl : ∀ {n : ℕ} → n ≡ n
  length-refl = refl

  empty : ∀ {B : List ℕ → Set} (v : Σ (List ℕ) B) → Has (fst v) →
          Σ (List ℕ) (λ xs → size xs ≡ zero)
  empty v head = pair [] length-refl

-- Quantity soundness for `--erasure`. Each variable of the context is
-- erased (@0) or runtime (@ω). Runtime code may use only runtime
-- variables. Erased positions, such as a type annotation or the bound
-- value of an erased let, may use every variable. Erasing those positions
-- then leaves a program whose value never depends on an erased variable.
module Quantities where
  data Quantity : Set where
    erased runtime : Quantity

  -- The mode in which an expression is checked.
  data Mode : Set where
    compile-time run-time : Mode

  -- The mode of a binding's value under a binder of quantity q.
  under : Mode → Quantity → Mode
  under run-time runtime = run-time
  under _ _ = compile-time

  data Expr : Set where
    var : ℕ → Expr
    lit : ℕ → Expr
    succ : Expr → Expr
    -- case on a natural: zero branch, and a successor branch binding the
    -- predecessor at runtime quantity
    case : Expr → Expr → Expr → Expr
    -- let @q x = bound in body
    bind : Quantity → Expr → Expr → Expr
    -- (value : type): the type is an erased position
    annotate : Expr → Expr → Expr

  Context : Set
  Context = List Quantity

  -- Uses m Γ e: e uses its variables as mode m allows.
  data Uses : Mode → Context → Expr → Set where
    here-runtime : ∀ {m Γ} → Uses m (runtime ∷ Γ) (var zero)
    here-erased : ∀ {q Γ} → Uses compile-time (q ∷ Γ) (var zero)
    there : ∀ {m q Γ i} → Uses m Γ (var i) → Uses m (q ∷ Γ) (var (suc i))
    lit : ∀ {m Γ n} → Uses m Γ (lit n)
    succ : ∀ {m Γ e} → Uses m Γ e → Uses m Γ (succ e)
    case : ∀ {m Γ e z s} → Uses m Γ e → Uses m Γ z → Uses m (runtime ∷ Γ) s →
      Uses m Γ (case e z s)
    bind : ∀ {m Γ q e b} → Uses (under m q) Γ e → Uses m (q ∷ Γ) b → Uses m Γ (bind q e b)
    annotate : ∀ {m Γ v t} → Uses m Γ v → Uses compile-time Γ t → Uses m Γ (annotate v t)

  Env : Set
  Env = List ℕ

  value-of : Env → ℕ → ℕ
  value-of [] _ = zero
  value-of (v ∷ _) zero = v
  value-of (_ ∷ ρ) (suc i) = value-of ρ i

  mutual
    eval : Env → Expr → ℕ
    eval ρ (var i) = value-of ρ i
    eval ρ (lit n) = n
    eval ρ (succ e) = suc (eval ρ e)
    eval ρ (case e z s) = branch ρ (eval ρ e) z s
    eval ρ (bind _ e b) = eval (eval ρ e ∷ ρ) b
    eval ρ (annotate v _) = eval ρ v

    branch : Env → ℕ → Expr → Expr → ℕ
    branch ρ zero z s = eval ρ z
    branch ρ (suc n) z s = eval (n ∷ ρ) s

  -- Remove the erased positions of runtime code: an erased binding binds
  -- zero and an annotation loses its type.
  erase : Expr → Expr
  erase (var i) = var i
  erase (lit n) = lit n
  erase (succ e) = succ (erase e)
  erase (case e z s) = case (erase e) (erase z) (erase s)
  erase (bind erased e b) = bind erased (lit zero) (erase b)
  erase (bind runtime e b) = bind runtime (erase e) (erase b)
  erase (annotate v _) = erase v

  -- Two environments agree on the runtime variables of Γ.
  data Agree : Context → Env → Env → Set where
    [] : Agree [] [] []
    runtime : ∀ {Γ ρ σ v} → Agree Γ ρ σ → Agree (runtime ∷ Γ) (v ∷ ρ) (v ∷ σ)
    erased : ∀ {Γ ρ σ v w} → Agree Γ ρ σ → Agree (erased ∷ Γ) (v ∷ ρ) (w ∷ σ)

  cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
  cong-suc refl = refl

  value-of-agrees : ∀ {Γ ρ σ i} → Agree Γ ρ σ → Uses run-time Γ (var i) → value-of ρ i ≡ value-of σ i
  value-of-agrees (runtime _) here-runtime = refl
  value-of-agrees (runtime a) (there u) = value-of-agrees a u
  value-of-agrees (erased a) (there u) = value-of-agrees a u

  -- The erased program, run on one environment, computes what the source
  -- program computes on any environment that agrees on runtime variables.
  mutual
    sound : ∀ {Γ ρ σ e} → Uses run-time Γ e → Agree Γ ρ σ → eval ρ (erase e) ≡ eval σ e
    sound u@here-runtime a = value-of-agrees a u
    sound u@(there _) a = value-of-agrees a u
    sound lit a = refl
    sound (succ u) a = cong-suc (sound u a)
    sound (case {e = e} ue uz us) a = branch-sound {e = e} ue uz us a (sound ue a)
    sound (bind {q = runtime} {e = e} ue ub) a = bind-runtime {e = e} ub a (sound ue a)
    sound (bind {q = erased} _ ub) a = sound ub (erased a)
    sound (annotate uv _) a = sound uv a

    branch-sound : ∀ {Γ ρ σ e z s} → Uses run-time Γ e → Uses run-time Γ z →
      Uses run-time (runtime ∷ Γ) s → Agree Γ ρ σ → eval ρ (erase e) ≡ eval σ e →
      branch ρ (eval ρ (erase e)) (erase z) (erase s) ≡ branch σ (eval σ e) z s
    branch-sound {ρ = ρ} {σ} {e} ue uz us a same with eval ρ (erase e) | eval σ e
    branch-sound _ uz us a refl | zero | .zero = sound uz a
    branch-sound _ uz us a refl | suc n | .(suc n) = sound us (runtime a)

    bind-runtime : ∀ {Γ ρ σ e b} → Uses run-time (runtime ∷ Γ) b → Agree Γ ρ σ →
      eval ρ (erase e) ≡ eval σ e → eval (eval ρ (erase e) ∷ ρ) (erase b) ≡ eval (eval σ e ∷ σ) b
    bind-runtime {ρ = ρ} {σ} {e} ub a same with eval ρ (erase e) | eval σ e
    bind-runtime ub a refl | v | .v = sound ub (runtime a)

  -- An environment with one value for each variable of the context.
  data Fits : Context → Env → Set where
    [] : Fits [] []
    _∷_ : ∀ {q Γ ρ} v → Fits Γ ρ → Fits (q ∷ Γ) (v ∷ ρ)

  reflexive : ∀ {Γ ρ} → Fits Γ ρ → Agree Γ ρ ρ
  reflexive [] = []
  reflexive {runtime ∷ _} (_ ∷ f) = runtime (reflexive f)
  reflexive {erased ∷ _} (_ ∷ f) = erased (reflexive f)

  -- Noninterference: changing only erased variables does not change the
  -- value of runtime code.
  noninterference : ∀ {Γ ρ σ e} → Uses run-time Γ e → Fits Γ ρ → Agree Γ ρ σ → eval ρ e ≡ eval σ e
  noninterference {ρ = ρ} {σ} {e} u f a = across (sound u (reflexive f)) (sound u a)
    where
      across : ∀ {x y z : ℕ} → x ≡ y → x ≡ z → y ≡ z
      across refl refl = refl

  data Empty : Set where

  -- let @0 x = 1 in x uses an erased variable at runtime. The check
  -- rejects it, and erasing it would change its value from 1 to 0.
  leak : Expr
  leak = bind erased (lit 1) (var zero)

  leak-rejected : Uses run-time [] leak → Empty
  leak-rejected (bind _ ())

  leak-value : eval [] leak ≡ 1
  leak-value = refl

  leak-erased : eval [] (erase leak) ≡ 0
  leak-erased = refl

  -- let @0 x = 1 in (2 : x): the erased variable may appear in a type.
  typed : Uses run-time [] (bind erased (lit 1) (annotate (lit 2) (var zero)))
  typed = bind lit (annotate lit here-erased)

  -- Under an erased binder, the bound value may use erased variables.
  resurrected : Uses run-time (erased ∷ []) (bind erased (succ (var zero)) (lit 0))
  resurrected = bind (succ here-erased) lit
