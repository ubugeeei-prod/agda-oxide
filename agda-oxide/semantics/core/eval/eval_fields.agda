{-# OPTIONS --safe --without-K #-}

module eval_fields where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.List using (List; []; _∷_)
open import eval_bounds using (+-suc; +-zero)

-- Applying a lambda prefix pushes its arguments in call order. The variable
-- at the selected binder is indexed by the number of arguments after it.
module CurriedProjection (V : Set) where
  size : List V → ℕ
  size [] = zero
  size (_ ∷ xs) = suc (size xs)

  read-slot : List V → ℕ → Maybe V
  read-slot [] _ = nothing
  read-slot (x ∷ xs) zero = just x
  read-slot (x ∷ xs) (suc i) = read-slot xs i

  bind-prefix : List V → List V → List V
  bind-prefix [] env = env
  bind-prefix (x ∷ xs) env = bind-prefix xs (x ∷ env)

  captured : ∀ xs env i →
    read-slot (bind-prefix xs env) (i + size xs) ≡ read-slot env i
  captured [] env i rewrite +-zero i = refl
  captured (x ∷ xs) env i rewrite +-suc i (size xs) = captured xs (x ∷ env) (suc i)

  _++_ : List V → List V → List V
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  supplied : ∀ before x after env →
    read-slot (bind-prefix (before ++ (x ∷ after)) env) (size after) ≡ just x
  supplied [] x after env = captured after (x ∷ env) zero
  supplied (y ∷ before) x after env = supplied before x after (y ∷ env)

  -- A contiguous run in the caller's environment starts with the rightmost
  -- argument. Collecting that run for a call reverses it; binding the
  -- arguments places the run in its original order above the captures.
  collect-run : List V → List V → List V
  collect-run [] args = args
  collect-run (x ∷ xs) args = collect-run xs (x ∷ args)

  bind-run : ∀ xs args env →
    bind-prefix (collect-run xs args) env ≡ bind-prefix args (xs ++ env)
  bind-run [] args env = refl
  bind-run (x ∷ xs) args env = bind-run xs (x ∷ args) env

  run-binder : ∀ before x after env →
    read-slot ((before ++ (x ∷ after)) ++ env) (size before) ≡ just x
  run-binder [] x after env = refl
  run-binder (y ∷ before) x after env = run-binder before x after env

  run-capture : ∀ xs env i →
    read-slot (xs ++ env) (size xs + i) ≡ read-slot env i
  run-capture [] env i = refl
  run-capture (x ∷ xs) env i = run-capture xs env i

-- Higher path applications expose the newest coordinate first.
-- Collecting towards the head then binding in source order restores
-- the environment for the constructor branch.
module PathCoordinates (V : Set) where
  open CurriedProjection V using (size; read-slot; bind-prefix; captured)

  data Spine : Set where
    head : Spine
    apply : Spine → V → Spine

  collect : Spine → List V → List V
  collect head acc = acc
  collect (apply path i) acc = collect path (i ∷ acc)

  branch : Spine → List V → List V
  branch head fields = fields
  branch (apply path i) fields = i ∷ branch path fields

  order : ∀ path acc fields →
    bind-prefix (collect path acc) fields ≡ bind-prefix acc (branch path fields)
  order head acc fields = refl
  order (apply path i) acc fields = order path (i ∷ acc) fields

  newest : ∀ path i fields →
    read-slot (bind-prefix (collect (apply path i) []) fields) zero ≡ just i
  newest path i fields rewrite order path (i ∷ []) fields = refl

  original-field : ∀ path fields n →
    read-slot (bind-prefix (collect path []) fields) (n + size (collect path []))
      ≡ read-slot fields n
  original-field path fields n = captured (collect path []) fields n

-- The terminal instruction projects the current record and applies the
-- unconsumed arguments. Its observation may itself block or fail.
module FieldCall {V R : Set} (finish : V → List V → R) where
  ordinary : ℕ → List V → List V → Maybe R
  ordinary zero [] args = nothing
  ordinary zero (record-value ∷ env) args = just (finish record-value args)
  ordinary (suc n) env [] = nothing
  ordinary (suc n) env (next ∷ args) = ordinary n (next ∷ env) args

  direct : ℕ → V → List V → Maybe R
  direct zero current args = just (finish current args)
  direct (suc n) current [] = nothing
  direct (suc n) current (next ∷ args) = direct n next args

  agrees : ∀ n current env args →
    direct n current args ≡ ordinary n (current ∷ env) args
  agrees zero current env args = refl
  agrees (suc n) current env [] = refl
  agrees (suc n) current env (x ∷ xs) = agrees n x (current ∷ env) xs

  open CurriedProjection V using (size; _++_)

  -- At the split between the caller's body and its surplus arguments
  -- the very same parameter prefix must leave the field unapplied.
  awaiting-record : ∀ before first →
    direct (suc (size before)) first before ≡ nothing
  awaiting-record [] first = refl
  awaiting-record (x ∷ xs) first = awaiting-record xs x

  -- A saturated call finishes with its rightmost argument and no surplus.
  saturated : ∀ before first record-value →
    direct (suc (size before)) first (before ++ (record-value ∷ [])) ≡
    just (finish record-value [])
  saturated [] first record-value = refl
  saturated (x ∷ xs) first record-value = saturated xs x record-value

  selected : ∀ params env receiver args →
    ordinary (suc (size params)) env (params ++ (receiver ∷ args)) ≡
      just (finish receiver args)
  selected [] env receiver args = refl
  selected (x ∷ xs) env receiver args = selected xs (x ∷ env) receiver args

  -- The equivalence projection consumes its parameters and the record.
  -- Its result is applied to the transported element, even if that blocks.
  image : ∀ params env equiv element →
    ordinary (suc (size params)) env (params ++ (equiv ∷ element ∷ [])) ≡
      just (finish equiv (element ∷ []))
  image params env equiv element = selected params env equiv (element ∷ [])

-- An alias forwards the closure's captures to plain binders. The first
-- field receives the selected record after its parameters. The second
-- field is applied to the fresh variable and then the captured argument.
module ProjectedRelation {V R : Set} (first : V → V)
                         (second : V → List V → R) where
  open CurriedProjection V using (size; read-slot; bind-prefix; collect-run; bind-run; run-binder; _++_)
  module Inner = FieldCall (λ v _ → first v)
  module Outer = FieldCall second

  receiver : ∀ before r after →
    read-slot (bind-prefix (collect-run (before ++ (r ∷ after)) []) [])
      (size before) ≡ just r
  receiver before r after rewrite bind-run (before ++ (r ∷ after)) [] [] =
    run-binder before r after []

  lifted : Maybe V → List V → List V → V → V → Maybe R
  lifted nothing ps qs x y = nothing
  lifted (just r) ps qs x y with Inner.ordinary (suc (size ps)) [] (ps ++ (r ∷ []))
  ... | nothing = nothing
  ... | just s = Outer.ordinary (suc (size qs)) [] (qs ++ (s ∷ x ∷ y ∷ []))

  agrees : ∀ before r after ps qs x y →
    lifted (read-slot (bind-prefix (collect-run (before ++ (r ∷ after)) []) [])
      (size before)) ps qs x y ≡ just (second (first r) (x ∷ y ∷ []))
  agrees before r after ps qs x y
    rewrite receiver before r after | Inner.selected ps [] r [] =
      Outer.selected qs [] (first r) (x ∷ y ∷ [])

-- A generated eta body forwards one telescope to the two helpers.
-- The second helper may have a type depending on the first result.
-- A further projection is the continuation of the selected field.
module EtaFields {Args : Set} (A : Args → Set) (B : (xs : Args) → A xs → Set)
                 (left : (xs : Args) → A xs)
                 (right : (xs : Args) → B xs (left xs)) where
  open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

  build : (xs : Args) → Σ (A xs) (B xs)
  build xs = left xs , right xs

  select-first : ∀ xs {R : A xs → Set} (k : (a : A xs) → R a) →
    k (fst (build xs)) ≡ k (left xs)
  select-first xs k = refl

  select-second : ∀ xs {R : B xs (left xs) → Set}
    (k : (b : B xs (left xs)) → R b) → k (snd (build xs)) ≡ k (right xs)
  select-second xs k = refl

  -- A wrapper may select a dependent field only when it passes
  -- the original argument tuple to its producer unchanged.
  forward : ∀ {R : Set} (observe : (xs : Args) → Σ (A xs) (B xs) → R)
              {xs ys : Args} → ys ≡ xs →
    observe ys (build ys) ≡ observe xs (left xs , right xs)
  forward observe refl = refl

module ConstructorAlias (V : Set) where
  open CurriedProjection V using (read-slot; _++_)

  newest : List V → List V → Maybe V
  newest [] env = read-slot env zero
  newest (x ∷ xs) env = just x

  -- The bound alias prepends the value at slot zero to the branch scope.
  -- Its two innermost slots then refer to the same value.
  bound-slot : ℕ → List V → Maybe V
  bound-slot i [] = nothing
  bound-slot i (v ∷ vs) = read-slot (v ∷ v ∷ vs) i

  alias : ∀ fields env → bound-slot zero (fields ++ env) ≡ newest fields env
  alias [] [] = refl
  alias [] (v ∷ vs) = refl
  alias (v ∷ vs) env = refl

  original : ∀ fields env → bound-slot 1 (fields ++ env) ≡ newest fields env
  original [] [] = refl
  original [] (v ∷ vs) = refl
  original (v ∷ vs) env = refl

-- A field plan selects a type parameter with a fixed prefix of outer
-- variables. The arguments after it may depend on the point. Applying
-- the entire record and selecting that slot gives the same parameter
-- at every point. The telescope's earlier inputs are unchanged.
module RecordParameter (Point Value : Set) where
  open CurriedProjection Value using (size; read-slot; bind-prefix; _++_; supplied)

  Line = Point → Value

  at : Point → List Line → List Value
  at i [] = []
  at i (f ∷ fs) = f i ∷ at i fs

  constant : List Value → List Line
  constant [] = []
  constant (x ∷ xs) = (λ _ → x) ∷ constant xs

  prefix : ∀ i xs → at i (constant xs) ≡ xs
  prefix i [] = refl
  prefix i (x ∷ xs) rewrite prefix i xs = refl

  level : (universe : List Value → Value) → ∀ i xs →
    universe (at i (constant xs)) ≡ universe xs
  level universe i xs rewrite prefix i xs = refl

  selected : ∀ i xs (line : Line) rest →
    read-slot (bind-prefix (at i (constant xs) ++ at i (line ∷ rest)) [])
              (size (at i rest)) ≡ just (line i)
  selected i xs line rest rewrite prefix i xs = supplied xs (line i) (at i rest) []
