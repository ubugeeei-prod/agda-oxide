{-# OPTIONS --safe --without-K #-}

module eval where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Char.Properties using (primCharToNatInjective)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
open import Agda.Builtin.String.Properties
  using (primStringToListInjective; primStringFromListInjective)
open import Agda.Builtin.Strict using (primForce; primForceLemma)
open import Agda.Builtin.Word using (Word64; primWord64FromNat; primWord64ToNat)
open import Agda.Builtin.Word.Properties using (primWord64ToNatInjective)

-- A numeral has a ready head. A variable needs the propositional witness.
strict-ready : ∀ (f : ℕ → ℕ) → primForce 2 f ≡ f 2
strict-ready f = refl

strict-witness : ∀ (x : ℕ) (f : ℕ → ℕ) → primForce x f ≡ f x
strict-witness x f = primForceLemma x f

word-zero : primWord64ToNat (primWord64FromNat 0) ≡ 0
word-zero = refl

word-low-boundary : primWord64ToNat (primWord64FromNat 4294967295) ≡ 4294967295
word-low-boundary = refl

word-high-boundary : primWord64ToNat (primWord64FromNat 4294967296) ≡ 4294967296
word-high-boundary = refl

word-tagged-maximum : primWord64ToNat (primWord64FromNat 4611686018427387903) ≡ 4611686018427387903
word-tagged-maximum = refl

-- A simultaneous predecessor call can change the accumulator's type.
-- Its result for strictly ordered inputs is independent of that argument.
module StrictDescent {a b} (P : ℕ → ℕ → Set a) (B : Set b)
    (base : B) (other : (n : ℕ) → P n zero → B)
    (step : (n m : ℕ) → P (suc n) (suc m) → P n m) where
  open import Agda.Builtin.Nat using (_<_)

  run : (n m : ℕ) → P n m → B
  run n zero p = other n p
  run zero (suc m) p = base
  run (suc n) (suc m) p = run n m (step n m p)

  strict : (n m : ℕ) (p : P n m) → (n < m) ≡ true → run n m p ≡ base
  strict zero zero p ()
  strict (suc n) zero p ()
  strict zero (suc m) p lt = refl
  strict (suc n) (suc m) p lt = strict n m (step n m p) lt

-- A tail call on both predecessors preserves the result after removing
-- the common successor prefix. Both terminal cases stay with the caller.
module CommonDescent where
  common : ℕ → ℕ → ℕ
  common m zero = zero
  common zero (suc n) = zero
  common (suc m) (suc n) = suc (common m n)

  chain : ∀ {a} {A : Set a} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  chain refl q = q

  reduce : ∀ {a} {A : Set a} (f : ℕ → ℕ → A)
    → (∀ m n → f (suc m) (suc n) ≡ f m n)
    → ∀ m n → f m n ≡ f (m - common m n) (n - common m n)
  reduce f step m zero = refl
  reduce f step zero (suc n) = refl
  reduce f step (suc m) (suc n) = chain (step m n) (reduce f step m n)

module WideNaturals where
  open import Agda.Builtin.Nat using (_*_; div-helper; mod-helper)
  open import Agda.Builtin.String using (primShowNat)

  carry : suc 4611686018427387903 ≡ 4611686018427387904
  carry = refl
  back : 4611686018427387904 - 1 ≡ 4611686018427387903
  back = refl
  product : 4294967296 * 4294967296 ≡ 18446744073709551616
  product = refl
  hex : 0x1_0000_0000_0000_0000 ≡ 18446744073709551616
  hex = refl
  word : primWord64ToNat (primWord64FromNat 18446744073709551615) ≡ 18446744073709551615
  word = refl
  wrap : primWord64ToNat (primWord64FromNat 18446744073709551617) ≡ 1
  wrap = refl
  decimal : primShowNat 18446744073709551616 ≡ "18446744073709551616"
  decimal = refl
  quotient : div-helper 0 2 18446744073709551616 2 ≡ 6148914691236517205
  quotient = refl
  remainder : mod-helper 0 2 18446744073709551616 2 ≡ 1
  remainder = refl
  pred : ℕ → ℕ
  pred zero = zero
  pred (suc n) = n
  boundary : pred 4611686018427387904 ≡ 4611686018427387903
  boundary = refl

word-injective-refl : ∀ (word : Word64) →
  primWord64ToNatInjective word word refl ≡ refl
word-injective-refl word = refl

char-code : primCharToNat 'λ' ≡ 955
char-code = refl

char-injective-refl : ∀ (char : Char) →
  primCharToNatInjective char char refl ≡ refl
char-injective-refl char = refl

string-to-list-injective-refl : ∀ (text : String) →
  primStringToListInjective text text refl ≡ refl
string-to-list-injective-refl text = refl

string-from-list-injective-refl : ∀ (chars : List Char) →
  primStringFromListInjective chars chars refl ≡ refl
string-from-list-injective-refl chars = refl

string-list-round-trip : primStringFromList (primStringToList "λ😀") ≡ "λ😀"
string-list-round-trip = refl

list-string-round-trip : primStringToList (primStringFromList ('λ' ∷ [])) ≡ ('λ' ∷ [])
list-string-round-trip = refl

-- Terms name a variable by its distance from the innermost binder (an index);
-- values name it by its distance from the outermost (a level). With n
-- variables in scope the two are related by ⌊ n , x ⌋ = n ∸ suc x.

⌊_,_⌋ : (n x : ℕ) → ℕ
⌊ n , x ⌋ = n - suc x

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl

+-∸-cancelˡ : ∀ m n → (m + n) - m ≡ n
+-∸-cancelˡ zero n = refl
+-∸-cancelˡ (suc m) n = +-∸-cancelˡ m n

module OpenAddition where
  predecessor : ∀ {x y} → suc x ≡ suc y → x ≡ y
  predecessor refl = refl

  -- Peeling the same suspended prefix preserves the original obligation.
  cancel : ∀ k {x y} → k + x ≡ k + y → x ≡ y
  cancel zero p = p
  cancel (suc k) p = cancel k (predecessor p)

  extend : ∀ k {x y} → x ≡ y → k + x ≡ k + y
  extend k refl = refl

  -- In an open context, the tail is a rigid head with its eliminations.
  -- The caller supplies the typed comparison of those complete tails.
  -- Addition here splits on its first argument.
  module Rigid (Tail : Set) (same : Tail → Tail → Set) where
    data Normal : Set where
      z : Normal
      var : Tail → Normal
      s : Normal → Normal

    prefix : ℕ → Normal → Normal
    prefix zero t = t
    prefix (suc n) t = s (prefix n t)

    data Converts : Normal → Normal → Set where
      zeros : Converts z z
      rigid : ∀ {x y} → same x y → Converts (var x) (var y)
      step : ∀ {u v} → Converts u v → Converts (s u) (s v)

    -- After the common successors, unequal counts would compare a
    -- successor against a rigid head. Neither can convert to the other.
    counts : ∀ m n {x y} →
      Converts (prefix m (var x)) (prefix n (var y)) → m ≡ n
    counts zero zero (rigid eq) = refl
    counts zero (suc n) ()
    counts (suc m) zero ()
    counts (suc m) (suc n) (step eq) rewrite counts m n eq = refl

    tails : ∀ n {x y} →
      Converts (prefix n (var x)) (prefix n (var y)) → same x y
    tails zero (rigid eq) = eq
    tails (suc n) (step eq) = tails n eq

    restore : ∀ n {x y} → same x y →
      Converts (prefix n (var x)) (prefix n (var y))
    restore zero eq = rigid eq
    restore (suc n) eq = step (restore n eq)

    data Empty : Set where

    -- A numeral reaches zero instead of a rigid tail.
    no-literal : ∀ m n {x} → Converts (prefix m (var x)) (prefix n z) → Empty
    no-literal zero zero ()
    no-literal zero (suc n) ()
    no-literal (suc m) zero ()
    no-literal (suc m) (suc n) (step eq) = no-literal m n eq

    -- One observation returns a predecessor that is still compact.
    data Offset : Set where
      offset : ℕ → Tail → Offset

    data View : Set where
      blocked : Tail → View
      successor : Offset → View

    observe : Offset → View
    observe (offset zero x) = blocked x
    observe (offset (suc n) x) = successor (offset n x)

    expand : Offset → Normal
    expand (offset n x) = prefix n (var x)

    expose : View → Normal
    expose (blocked x) = var x
    expose (successor rest) = s (expand rest)

    observe-correct : ∀ a → expose (observe a) ≡ expand a
    observe-correct (offset zero x) = refl
    observe-correct (offset (suc n) x) = refl

    peel : ℕ → Offset → Maybe Offset
    peel zero a = just a
    peel (suc k) a with observe a
    ... | blocked _ = nothing
    ... | successor rest = peel k rest

    peel-prefix : ∀ k n x → peel k (offset (k + n) x) ≡ just (offset n x)
    peel-prefix zero n x = refl
    peel-prefix (suc k) n x = peel-prefix k n x

    stop-at-tail : ∀ n x → peel (suc n) (offset n x) ≡ nothing
    stop-at-tail zero x = refl
    stop-at-tail (suc n) x = stop-at-tail n x

    -- Re-evaluating the quoted application with a concrete tail gives
    -- the same numeral as substituting through every eager successor.
    substitute : (Tail → ℕ) → Normal → Normal
    substitute ρ z = z
    substitute ρ (var x) = prefix (ρ x) z
    substitute ρ (s t) = s (substitute ρ t)

    concrete : ∀ ρ n x →
      substitute ρ (expand (offset n x)) ≡ prefix (n + ρ x) z
    concrete ρ zero x = refl
    concrete ρ (suc n) x rewrite concrete ρ n x = refl

    -- An assignment respecting the comparison of the tails preserves
    -- every successful open comparison.
    preserves : ∀ ρ → (∀ {x y} → same x y → ρ x ≡ ρ y) →
      ∀ {u v} → Converts u v → substitute ρ u ≡ substitute ρ v
    preserves ρ respects zeros = refl
    preserves ρ respects (rigid eq) rewrite respects eq = refl
    preserves ρ respects (step eq) rewrite preserves ρ respects eq = refl

  -- A failed open comparison need not stay unequal under substitution.
  -- Assigning 1 to one variable and 0 to the other closes the gap.
  module ClosingExample where
    open Rigid ℕ (λ x y → x ≡ y) using (Converts; counts; Empty; offset; expand; substitute)

    gap : ∀ n → n ≡ suc n → Empty
    gap zero ()
    gap (suc n) eq = gap n (predecessor eq)

    distinct : ∀ n →
      Converts (expand (offset n 1)) (expand (offset (suc n) 0)) → Empty
    distinct n eq = gap n (counts n (suc n) eq)

    coincide : ∀ n →
      substitute (λ x → x) (expand (offset n 1)) ≡
      substitute (λ x → x) (expand (offset (suc n) 0))
    coincide zero = refl
    coincide (suc n) rewrite coincide n = refl

+-zero : ∀ m → m + 0 ≡ m
+-zero zero = refl
+-zero (suc m) rewrite +-zero m = refl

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

-- A named helper forwards a macro operand through a simple leaf.
-- The source includes its lexical context. Evaluation may identify
-- different sources, so pair them with fresh leaf bindings by position.
module OperandCapture (Source Value : Set) (evaluate : Source → Value) where
  data Cell : Set where
    cell : Source → Value → Cell

  module Sources = CurriedProjection Source
  module Values = CurriedProjection Value
  module Cells = CurriedProjection Cell

  values : List Source → List Value
  values [] = []
  values (x ∷ xs) = evaluate x ∷ values xs

  tagged : List Source → List Cell
  tagged [] = []
  tagged (x ∷ xs) = cell x (evaluate x) ∷ tagged xs

  -- Align the reversed operand spine with the leaf environment.
  zip : List Source → List Value → Maybe (List Cell)
  zip [] [] = just []
  zip [] (_ ∷ _) = nothing
  zip (_ ∷ _) [] = nothing
  zip (x ∷ xs) (v ∷ vs) with zip xs vs
  ... | nothing = nothing
  ... | just cells = just (cell x v ∷ cells)

  -- Alignment cannot silently truncate either list.
  same-size : ∀ xs vs cs → zip xs vs ≡ just cs → Sources.size xs ≡ Values.size vs
  same-size [] [] cs ok = refl
  same-size (x ∷ xs) (v ∷ vs) cs ok with zip xs vs in rest
  same-size (x ∷ xs) (v ∷ vs) cs () | nothing
  ... | just tail rewrite same-size xs vs tail rest = refl

  -- Binding arguments first and zipping afterwards gives the same
  -- cells as tagging the original operands before binding.
  align : ∀ xs src env cs → zip src env ≡ just cs →
    zip (Sources.bind-prefix xs src) (Values.bind-prefix (values xs) env) ≡
      just (Cells.bind-prefix (tagged xs) cs)
  align [] src env cs ok = ok
  align (x ∷ xs) src env cs ok =
    align xs (x ∷ src) (evaluate x ∷ env) (cell x (evaluate x) ∷ cs) pushed
    where
      pushed : zip (x ∷ src) (evaluate x ∷ env) ≡ just (cell x (evaluate x) ∷ cs)
      pushed rewrite ok = refl

  capture : List Source → ℕ → Maybe Cell
  capture xs i with zip (Sources.bind-prefix xs []) (Values.bind-prefix (values xs) [])
  ... | nothing = nothing
  ... | just cs = Cells.read-slot cs i

  tag-size : ∀ xs → Sources.size xs ≡ Cells.size (tagged xs)
  tag-size [] = refl
  tag-size (x ∷ xs) rewrite tag-size xs = refl

  tag-split : ∀ xs ys →
    tagged (Sources._++_ xs ys) ≡ Cells._++_ (tagged xs) (tagged ys)
  tag-split [] ys = refl
  tag-split (x ∷ xs) ys rewrite tag-split xs ys = refl

  -- The de Bruijn index is the number of operands after x. The
  -- operands on either side may have exactly the same value as x.
  position : ∀ before x after →
    capture (Sources._++_ before (x ∷ after)) (Sources.size after) ≡
      just (cell x (evaluate x))
  position before x after
    rewrite align (Sources._++_ before (x ∷ after)) [] [] [] refl
          | tag-split before (x ∷ after)
          | tag-size after =
    Cells.supplied (tagged before) (cell x (evaluate x)) (tagged after) []

  -- Even given every source in the call, a selector that only observes
  -- the chosen operand through its value must conflate equal values.
  collision : ∀ xs x y → evaluate x ≡ evaluate y →
    (pick : List Source → Value → Maybe Source) →
    pick xs (evaluate x) ≡ just x → pick xs (evaluate y) ≡ just y → x ≡ y
  collision xs x y eq pick left right = unique (move eq left) right
    where
      move : ∀ {u v} → u ≡ v → pick xs u ≡ just x → pick xs v ≡ just x
      move refl proof = proof

      unique : ∀ {result a b} → result ≡ just a → result ≡ just b → a ≡ b
      unique refl refl = refl

module EqualOperands where
  data Syntax : Set where
    literal : ℕ → Syntax
    identity : Syntax → Syntax

  evaluate : Syntax → ℕ
  evaluate (literal n) = n
  evaluate (identity s) = evaluate s

  open OperandCapture Syntax ℕ evaluate using (cell; capture; position; collision)

  -- In a call f 4 (id 4), both arguments evaluate to 4. A helper
  -- forwarding either variable must preserve the respective syntax.
  plain wrapped : Syntax
  plain = literal 4
  wrapped = identity plain

  args : List Syntax
  args = plain ∷ wrapped ∷ []

  first : capture args 1 ≡ just (cell plain 4)
  first = position [] plain (wrapped ∷ [])

  last : capture args 0 ≡ just (cell wrapped 4)
  last = position (plain ∷ []) wrapped []

  data Empty : Set where

  different : plain ≡ wrapped → Empty
  different ()

  no-value-selector : ∀ (pick : List Syntax → ℕ → Maybe Syntax) →
    pick args (evaluate plain) ≡ just plain →
    pick args (evaluate wrapped) ≡ just wrapped → Empty
  no-value-selector pick p q = different (collision args plain wrapped refl pick p q)

-- The leading Bind nodes before a case-tree operation consume one argument
-- each. Grouping two nodes must leave the same state at that operation, or
-- at the first binder without an argument.
module CaseBindPrefix (V : Set) where
  data Stop : Set where
    stop : ℕ → List V → ℕ → List V → Stop

  single paired : ℕ → List V → ℕ → List V → Stop
  single zero env size args = stop zero env size args
  single (suc n) env size [] = stop (suc n) env size []
  single (suc n) env size (a ∷ args) = single n (a ∷ env) (suc size) args

  paired (suc (suc n)) env size (a ∷ b ∷ args) =
    paired n (b ∷ a ∷ env) (suc (suc size)) args
  paired n env size args = single n env size args

  agrees : ∀ n env size args → paired n env size args ≡ single n env size args
  agrees zero env size args = refl
  agrees (suc zero) env size args = refl
  agrees (suc (suc n)) env size [] = refl
  agrees (suc (suc n)) env size (a ∷ []) = refl
  agrees (suc (suc n)) env size (a ∷ b ∷ args) =
    agrees n (b ∷ a ∷ env) (suc (suc size)) args

+-∸-cancelʳ : ∀ m n → (m + n) - n ≡ m
+-∸-cancelʳ m zero rewrite +-zero m = refl
+-∸-cancelʳ m (suc n) rewrite +-suc m n = +-∸-cancelʳ m n

-- A plain binder prefix ends in the pair and then the point. Projecting
-- slot one gives the same field for every point, regardless of the prefix.
module ConstantPathField (V : Set) (get : V → V) where
  open CaseBindPrefix V using (Stop; stop; single; paired; agrees)

  select : Stop → Maybe V
  select (stop zero (_ ∷ x ∷ _) _ []) = just (get x)
  select _ = nothing

  arity : List V → ℕ
  arity [] = suc (suc zero)
  arity (_ ∷ xs) = suc (arity xs)

  supply : List V → V → V → List V
  supply [] x i = x ∷ i ∷ []
  supply (a ∷ xs) x i = a ∷ supply xs x i

  single-field : ∀ xs env n x i →
    select (single (arity xs) env n (supply xs x i)) ≡ just (get x)
  single-field [] env n x i = refl
  single-field (a ∷ xs) env n x i = single-field xs (a ∷ env) (suc n) x i

  project : ∀ xs env n x i →
    select (paired (arity xs) env n (supply xs x i)) ≡ just (get x)
  project xs env n x i rewrite agrees (arity xs) env n (supply xs x i) =
    single-field xs env n x i

-- A scope of l + suc k variables has l variables outside the one at level l
-- and k inside it.

-- The variable at level l has index k …
level⇒index : ∀ l k → ⌊ l + suc k , l ⌋ ≡ k
level⇒index zero k = refl
level⇒index (suc l) k = level⇒index l k

-- … and the variable at index k has level l, so quoting a value and
-- evaluating the result name the same variable.
index⇒level : ∀ l k → ⌊ l + suc k , k ⌋ ≡ l
index⇒level l k rewrite +-suc l k = +-∸-cancelʳ l k

-- The conversion is an involution on variables in scope.
⌊⌋-involutive : ∀ l k → ⌊ l + suc k , ⌊ l + suc k , l ⌋ ⌋ ≡ l
⌊⌋-involutive l k rewrite level⇒index l k = index⇒level l k

-- The innermost variable has index 0 and the highest level.
innermost : ∀ n → ⌊ suc n , n ⌋ ≡ 0
innermost zero = refl
innermost (suc n) = innermost n

-- Entering a binder shifts every existing index by one and leaves every
-- level unchanged, which is why values need no shifting.
under-binder : ∀ l k → ⌊ suc (l + suc k) , l ⌋ ≡ suc ⌊ l + suc k , l ⌋
under-binder l k rewrite level⇒index l k | +-suc l k = shifted l k
  where
  shifted : ∀ l k → suc (l + k) - l ≡ suc k
  shifted zero k = refl
  shifted (suc l) k = shifted l k

-- This is the arithmetic of variables only. Closures, case trees, and the
-- level normal form are covered by the executable cases and by core.agda.

module Levels where
  open import Agda.Primitive using (Level; lsuc; _⊔_)

  -- Adding an independent atom to a maximum keeps the meaning of its tail.
  independent : ∀ {a b c : Level} →
    Set (a ⊔ (b ⊔ c)) → Set ((a ⊔ b) ⊔ c)
  independent A = A

  -- Repeated atoms still contribute the largest offset.
  repeated : ∀ {a b : Level} →
    Set (a ⊔ (b ⊔ lsuc a)) → Set (lsuc a ⊔ b)
  repeated A = A

------------------------------------------------------------------------
-- Literal case lookup reads only inside the table

-- `literal_branch` searches the sorted literal cases of a case tree and
-- reads `cases` with `Iarray.unsafe_get` at `lower + (upper - lower) / 2`,
-- recursing on `[lower, middle)` or `[middle + 1, upper)`. The model takes
-- the comparison with each key as an input and proves that every index the
-- search reads lies in the range it started with, so a search over
-- `[0, length cases)` never reads outside the table. `/` is Agda's builtin
-- `div-helper`, equal to OCaml's `/` on these non-negative operands. Literal
-- comparison, the work charge, and the branch returned are not modelled;
-- this is not a refinement proof of eval.ml.

open import Agda.Builtin.Nat using (div-helper) renaming (_<_ to _<ᵇ_)
open import Agda.Builtin.Bool using (Bool; true; false)

infix 4 _≤_
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤n
≤-refl (suc n) = s≤s (≤-refl n)

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n q = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

div-bounded : ∀ k m n j → div-helper k m n j ≤ k + n
div-bounded k m zero j rewrite +-zero k = ≤-refl k
div-bounded k m (suc n) zero rewrite +-suc k n = div-bounded (suc k) m n m
div-bounded k m (suc n) (suc j) rewrite +-suc k n = ≤-step (div-bounded k m n j)

middle : ℕ → ℕ → ℕ
middle lower upper = lower + div-helper 0 1 (upper - lower) 1

-- The midpoint of a non-empty range lies inside it.
data Inside (lower upper index : ℕ) : Set where
  inside : lower ≤ index → suc index ≤ upper → Inside lower upper index

middle-inside : ∀ lower upper → suc lower ≤ upper →
  Inside lower upper (middle lower upper)
middle-inside zero (suc upper) nonempty = inside z≤n (half upper)
  where
  half : ∀ n → suc (div-helper 0 1 (suc n) 1) ≤ suc n
  half zero = s≤s z≤n
  half (suc n) = s≤s (div-bounded 1 1 n 1)
middle-inside (suc lower) (suc upper) (s≤s nonempty)
  with middle-inside lower upper nonempty
... | inside from below = inside (s≤s from) (s≤s below)

data Order : Set where
  less equal greater : Order

-- The indices `literal_branch` reads, given how the literal compares with
-- the key at each index.
probes : (ℕ → Order) → (fuel lower upper : ℕ) → List ℕ
probes order zero lower upper = []
probes order (suc fuel) lower upper with lower <ᵇ upper
... | false = []
... | true with order (middle lower upper)
...   | equal = middle lower upper ∷ []
...   | less = middle lower upper ∷ probes order fuel lower (middle lower upper)
...   | greater =
  middle lower upper ∷ probes order fuel (suc (middle lower upper)) upper

data All (P : ℕ → Set) : List ℕ → Set where
  [] : All P []
  _∷_ : ∀ {x xs} → P x → All P xs → All P (x ∷ xs)

widen : ∀ {lower upper lower′ upper′ xs} → lower ≤ lower′ → upper′ ≤ upper →
  All (Inside lower′ upper′) xs → All (Inside lower upper) xs
widen from to [] = []
widen from to (inside low high ∷ rest) =
  inside (≤-trans from low) (≤-trans high to) ∷ widen from to rest

<ᵇ-true : ∀ m n → (m <ᵇ n) ≡ true → suc m ≤ n
<ᵇ-true zero (suc n) p = s≤s z≤n
<ᵇ-true (suc m) (suc n) p = s≤s (<ᵇ-true m n p)

-- Every read lies in the range the search started with.
probes-inside : ∀ order fuel lower upper →
  All (Inside lower upper) (probes order fuel lower upper)
probes-inside order zero lower upper = []
probes-inside order (suc fuel) lower upper with lower <ᵇ upper in nonempty
... | false = []
... | true with middle-inside lower upper (<ᵇ-true lower upper nonempty)
...   | inside from below with order (middle lower upper)
...     | equal = inside from below ∷ []
...     | less =
  inside from below ∷
    widen (≤-refl lower) (≤-trans (≤-step (≤-refl _)) below)
      (probes-inside order fuel lower (middle lower upper))
...     | greater =
  inside from below ∷
    widen (≤-step from) (≤-refl upper)
      (probes-inside order fuel (suc (middle lower upper)) upper)

------------------------------------------------------------------------
-- Literal case lookup finds every present literal

-- The bounds above do not say that the search succeeds. Here the keys of
-- `cases` are a function from index to ℕ that is monotone on the searched
-- range, and the order of the literal with each key is the order on ℕ. The
-- model proves that a search returns only an index whose key equals the
-- literal, and that when the literal is the key at some index of the range,
-- the search returns an index whose key equals it. The OCaml search has no
-- fuel; the model's fuel is any bound on the range length, so a search over
-- `[0, length cases)` with fuel `length cases` behaves like the native one.
-- The model assumes `compare_literals` is a total order with which `cases`
-- is sorted, and it represents literals by natural numbers; the sorting at
-- case-tree construction, text and mixed literals, and the work charge are
-- not modelled. This is not a refinement proof of eval.ml.

open import Agda.Builtin.Maybe using (Maybe; nothing; just)

data ⊥ : Set where

infix 4 _<_
_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

data Compare (x y : ℕ) : Set where
  less : x < y → Compare x y
  equal : x ≡ y → Compare x y
  greater : y < x → Compare x y

cong-suc : ∀ {m n} → m ≡ n → suc m ≡ suc n
cong-suc refl = refl

compare : ∀ x y → Compare x y
compare zero zero = equal refl
compare zero (suc y) = less (s≤s z≤n)
compare (suc x) zero = greater (s≤s z≤n)
compare (suc x) (suc y) with compare x y
... | less below = less (s≤s below)
... | equal same = equal (cong-suc same)
... | greater above = greater (s≤s above)

search : (ℕ → ℕ) → ℕ → (fuel lower upper : ℕ) → Maybe ℕ
search key x zero lower upper = nothing
search key x (suc fuel) lower upper with lower <ᵇ upper
... | false = nothing
... | true with compare x (key (middle lower upper))
...   | equal _ = just (middle lower upper)
...   | less _ = search key x fuel lower (middle lower upper)
...   | greater _ = search key x fuel (suc (middle lower upper)) upper

data Found (key : ℕ → ℕ) (x : ℕ) : Maybe ℕ → Set where
  found : ∀ index → key index ≡ x → Found key x (just index)

sym : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
sym refl = refl

-- A returned index holds the literal.
search-sound : ∀ key x fuel lower upper index →
  search key x fuel lower upper ≡ just index → Found key x (just index)
search-sound key x zero lower upper index ()
search-sound key x (suc fuel) lower upper index with lower <ᵇ upper
... | false = λ ()
... | true with compare x (key (middle lower upper))
...   | equal same = λ where refl → found _ (sym same)
...   | less _ = search-sound key x fuel lower (middle lower upper) index
...   | greater _ = search-sound key x fuel (suc (middle lower upper)) upper index

Sorted : (ℕ → ℕ) → ℕ → ℕ → Set
Sorted key lower upper =
  ∀ i j → lower ≤ i → i ≤ j → j < upper → key i ≤ key j

narrow : ∀ {key lower upper lower′ upper′} → lower ≤ lower′ → upper′ ≤ upper →
  Sorted key lower upper → Sorted key lower′ upper′
narrow from to sorted i j low ordered high =
  sorted i j (≤-trans from low) ordered (≤-trans high to)

<-irrefl : ∀ {n} → n < n → ⊥
<-irrefl (s≤s below) = <-irrefl below

≤-<-trans : ∀ {l m n} → l ≤ m → m < n → l < n
≤-<-trans low high = ≤-trans (s≤s low) high

<-≤-trans : ∀ {l m n} → l < m → m ≤ n → l < n
<-≤-trans low high = ≤-trans low high

-- Either m ≤ n or n < m.
data Split (m n : ℕ) : Set where
  at-most : m ≤ n → Split m n
  above : n < m → Split m n

split : ∀ m n → Split m n
split zero n = at-most z≤n
split (suc m) zero = above (s≤s z≤n)
split (suc m) (suc n) with split m n
... | at-most below = at-most (s≤s below)
... | above over = above (s≤s over)

<ᵇ-false : ∀ m n → (m <ᵇ n) ≡ false → m < n → ⊥
<ᵇ-false zero (suc n) () below
<ᵇ-false (suc m) (suc n) result (s≤s below) = <ᵇ-false m n result below

≡-≤ : ∀ {l m n} → l ≡ m → m ≤ n → l ≤ n
≡-≤ refl below = below

≤-≡ : ∀ {l m n} → l ≤ m → m ≡ n → l ≤ n
≤-≡ below refl = below

-- A present literal is found when the fuel covers the range.
search-complete : ∀ key x fuel lower upper index →
  Sorted key lower upper → lower ≤ index → index < upper → key index ≡ x →
  upper ≤ lower + fuel → Found key x (search key x fuel lower upper)
search-complete key x zero lower upper index sorted low high present covered
  with <-irrefl (≤-trans (≤-<-trans low high) (≤-≡ covered (+-zero lower)))
... | ()
search-complete key x (suc fuel) lower upper index sorted low high present covered
  with lower <ᵇ upper in nonempty
... | false with <ᵇ-false lower upper nonempty (≤-<-trans low high)
...   | ()
search-complete key x (suc fuel) lower upper index sorted low high present covered
    | true with middle-inside lower upper (<ᵇ-true lower upper nonempty)
...   | inside from below with compare x (key (middle lower upper))
...     | equal same = found _ (sym same)
...     | less smaller with split (middle lower upper) index
...       | at-most later with <-irrefl (≤-trans (≡-≤ (cong-suc present) smaller)
                (sorted (middle lower upper) index from later high))
...         | ()
search-complete key x (suc fuel) lower upper index sorted low high present covered
    | true | inside from below | less smaller | above earlier =
  search-complete key x fuel lower (middle lower upper) index
    (narrow (≤-refl lower) (≤-trans (≤-step (≤-refl _)) below) sorted)
    low earlier present (shrink below covered)
  where
  shrink : ∀ {m u l f} → suc m ≤ u → u ≤ l + suc f → m ≤ l + f
  shrink {l = l} {f} (s≤s m≤) u≤ = unsuc (≤-trans (s≤s m≤) (≤-≡ u≤ (+-suc l f)))
    where
    unsuc : ∀ {a b} → suc a ≤ suc b → a ≤ b
    unsuc (s≤s below) = below
search-complete key x (suc fuel) lower upper index sorted low high present covered
    | true | inside from below | greater larger with split index (middle lower upper)
...       | at-most earlier with <-irrefl (≤-trans larger
                (≡-≤ (sym present) (sorted index (middle lower upper) low earlier below)))
...         | ()
search-complete key x (suc fuel) lower upper index sorted low high present covered
    | true | inside from below | greater larger | above later =
  search-complete key x fuel (suc (middle lower upper)) upper index
    (narrow (≤-step from) (≤-refl upper) sorted)
    later high present (grow from covered)
  where
  grow : ∀ {l m u f} → l ≤ m → u ≤ l + suc f → u ≤ suc m + f
  grow {l} {m} {u} {f} l≤m u≤ =
    ≤-trans u≤ (≡-≤ (+-suc l f) (s≤s (plus-mono l≤m)))
    where
    plus-mono : ∀ {a b} → a ≤ b → a + f ≤ b + f
    plus-mono z≤n = ≤-plus _
      where
      ≤-plus : ∀ b → f ≤ b + f
      ≤-plus zero = ≤-refl f
      ≤-plus (suc b) = ≤-step (≤-plus b)
    plus-mono (s≤s below) = s≤s (plus-mono below)

-- The native search over the whole table finds every present literal.
table-complete : ∀ key x length index → Sorted key 0 length →
  index < length → key index ≡ x → Found key x (search key x length 0 length)
table-complete key x length index sorted high present =
  search-complete key x length 0 length index sorted z≤n high present (≤-refl length)

------------------------------------------------------------------------
-- Abstract and opaque definitions are constants outside their scope

-- An `abstract` definition unfolds only inside the abstract block that
-- defines it, and an `opaque` one only where an `unfolding` clause names
-- it. Elsewhere conversion must treat it as a constant, so no check
-- outside the scope can depend on its body. agx refuses both blocks at
-- this commit; a lane is adding them. This section states the rule that
-- the implementation must meet.
--
-- The model has numerals, addition, and references to numbered
-- definitions. A definition is transparent or sealed in a scope. The
-- parameter `sees` says whether a location sees into a scope. It is the
-- enclosing-block test for `abstract` and the `unfolding` set for
-- `opaque`. Evaluation, with fuel, unfolds a sealed definition only when
-- the location of the check sees its scope and otherwise returns a
-- constant. Unfolding a transparent definition keeps the location of the
-- check, as Agda keeps the abstract mode of its environment. The section
-- proves:
--
-- * `hidden-irrelevant`: two signatures that differ only in bodies hidden
--   from a location evaluate every term alike there. So conversion
--   outside a scope cannot tell sealed bodies apart (`convertible-same`).
-- * `sealed-constant` and `sealed-unfolds`: outside its scope a sealed
--   definition is its constant, and inside it is its body.
-- * Evaluated examples: a sealed `d = zero` is not convertible with zero
--   outside its scope, and is inside it. A transparent definition whose
--   body mentions d does not expose d when it unfolds outside.
--
-- The model omits types, metavariables, pattern matching, and how a
-- location is computed from the module structure. It is a specification
-- of the rule, not a proof about `eval.ml` or `unify.ml`.
module SealedDefinitions {Loc Scope : Set} (sees : Loc → Scope → Bool) where
  data Term : Set where
    z : Term
    s : Term → Term
    plus : Term → Term → Term
    ref : ℕ → Term

  data Def : Set where
    transparent : Term → Def
    sealed : Scope → Term → Def

  Sig : Set
  Sig = ℕ → Def

  data Val : Set where
    vz : Val
    vs : Val → Val
    vconst : ℕ → Val
    vplus : Val → Val → Val

  plus-val : Val → Val → Val
  plus-val vz v = v
  plus-val (vs u) v = vs (plus-val u v)
  plus-val (vconst i) v = vplus (vconst i) v
  plus-val (vplus a b) v = vplus (vplus a b) v

  map-s : Maybe Val → Maybe Val
  map-s (just v) = just (vs v)
  map-s nothing = nothing

  both : Maybe Val → Maybe Val → Maybe Val
  both (just u) (just v) = just (plus-val u v)
  both _ _ = nothing

  open-if : Bool → Maybe Val → Maybe Val → Maybe Val
  open-if true body _ = body
  open-if false _ constant = constant

  eval : ℕ → Loc → Sig → Term → Maybe Val
  unfold : ℕ → Loc → Sig → ℕ → Def → Maybe Val

  eval zero l σ t = nothing
  eval (suc f) l σ z = just vz
  eval (suc f) l σ (s t) = map-s (eval f l σ t)
  eval (suc f) l σ (plus t u) = both (eval f l σ t) (eval f l σ u)
  eval (suc f) l σ (ref i) = unfold f l σ i (σ i)

  unfold f l σ i (transparent b) = eval f l σ b
  unfold f l σ i (sealed sc b) = open-if (sees l sc) (eval f l σ b) (just (vconst i))

  -- Two signatures that differ only where l cannot see.
  data Match (l : Loc) : Def → Def → Set where
    same-transparent : ∀ b → Match l (transparent b) (transparent b)
    same-visible : ∀ sc b → sees l sc ≡ true → Match l (sealed sc b) (sealed sc b)
    hidden : ∀ sc b b′ → sees l sc ≡ false → Match l (sealed sc b) (sealed sc b′)

  Outside : Loc → Sig → Sig → Set
  Outside l σ σ′ = ∀ i → Match l (σ i) (σ′ i)

  cong-maybe : ∀ (g : Maybe Val → Maybe Val) {a b} → a ≡ b → g a ≡ g b
  cong-maybe g refl = refl

  cong-both : ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → both a b ≡ both a′ b′
  cong-both refl refl = refl

  hidden-irrelevant : ∀ {l σ σ′} → Outside l σ σ′ → ∀ f t → eval f l σ t ≡ eval f l σ′ t
  unfold-irrelevant : ∀ {l σ σ′} → Outside l σ σ′ → ∀ f i {d d′} → Match l d d′ →
    unfold f l σ i d ≡ unfold f l σ′ i d′

  hidden-irrelevant o zero t = refl
  hidden-irrelevant o (suc f) z = refl
  hidden-irrelevant o (suc f) (s t) = cong-maybe map-s (hidden-irrelevant o f t)
  hidden-irrelevant o (suc f) (plus t u) =
    cong-both (hidden-irrelevant o f t) (hidden-irrelevant o f u)
  hidden-irrelevant o (suc f) (ref i) = unfold-irrelevant o f i (o i)

  unfold-irrelevant o f i (same-transparent b) = hidden-irrelevant o f b
  unfold-irrelevant {l} o f i (same-visible sc b p) rewrite p = hidden-irrelevant o f b
  unfold-irrelevant {l} o f i (hidden sc b b′ p) rewrite p = refl

  -- Conversion is agreement of the evaluated forms.
  record _⇔_ (A B : Set) : Set where
    constructor equivalent
    field
      to : A → B
      from : B → A

  trans : ∀ {A : Set} {x y w : A} → x ≡ y → y ≡ w → x ≡ w
  trans refl q = q

  convertible-same : ∀ {l σ σ′} → Outside l σ σ′ → ∀ f t u →
    (eval f l σ t ≡ eval f l σ u) ⇔ (eval f l σ′ t ≡ eval f l σ′ u)
  convertible-same o f t u = equivalent
    (λ p → trans (sym (hidden-irrelevant o f t)) (trans p (hidden-irrelevant o f u)))
    (λ p → trans (hidden-irrelevant o f t) (trans p (sym (hidden-irrelevant o f u))))

  sealed-constant : ∀ {l σ i sc b} f → σ i ≡ sealed sc b → sees l sc ≡ false →
    eval (suc f) l σ (ref i) ≡ just (vconst i)
  sealed-constant {l} {σ} {i} f p q rewrite p | q = refl

  sealed-unfolds : ∀ {l σ i sc b} f → σ i ≡ sealed sc b → sees l sc ≡ true →
    eval (suc f) l σ (ref i) ≡ eval f l σ b
  sealed-unfolds {l} {σ} {i} f p q rewrite p | q = refl

-- One scope; a location is inside it or not.
module SealedExamples where
  open import Agda.Builtin.Unit using (⊤; tt)

  within : Bool → ⊤ → Bool
  within l _ = l

  open SealedDefinitions within using
    (z; s; plus; ref; transparent; sealed; Sig; vz; vs; vconst; vplus; eval)

  -- Definition 0 is sealed with body zero; definition 1 is transparent
  -- and returns the successor of definition 0.
  sig : Sig
  sig zero = sealed tt z
  sig (suc zero) = transparent (s (ref 0))
  sig (suc (suc _)) = transparent z

  _ : eval 3 false sig (ref 0) ≡ just (vconst 0)
  _ = refl

  _ : eval 3 true sig (ref 0) ≡ eval 3 true sig z
  _ = refl

  _ : eval 4 false sig (ref 1) ≡ just (vs (vconst 0))
  _ = refl

  _ : eval 4 true sig (ref 1) ≡ just (vs vz)
  _ = refl

  _ : eval 4 false sig (plus (ref 0) (s z)) ≡ just (vplus (vconst 0) (vs vz))
  _ = refl

------------------------------------------------------------------------
-- The interval operations reduce at endpoints without changing values

-- `interval_connection` and `interval_negation` mirror upstream's
-- primIMin', primIMax', and primINeg'. A connection returns its absorbing
-- element, or its other operand, when one operand is an endpoint; the
-- left operand is looked at first. Negation swaps i0 and i1, cancels a
-- double negation, and moves inwards through ∧ and ∨ by De Morgan's laws.
-- Anything else stays an application.
--
-- The model reads expressions in the four-element De Morgan algebra `M`
-- (0 < a, b < 1, ~a = a, ~b = b), which generates the variety of De Morgan
-- algebras (Kalman, 1958; cited, not proved), as in `IntervalConversion`
-- of `unify.agda`. The section proves:
--
-- * `min-sound`, `max-sound`, `negate-sound`: each reduction step has the
--   value of the operation it replaces, under every valuation. So the
--   reductions preserve the denotation in the free De Morgan algebra.
-- * `no-endpoint`: an expression without i0 or i1 has the value a when
--   every atom has the value a, so no valuation-independent equation makes
--   it i0 or i1. The value a plays the role of ½ in the three-element
--   Kleene algebra.
--
-- The model omits metavariables, blocking, and how arguments are forced.
-- It is a specification of the reductions, not a refinement proof of
-- `eval.ml`.
module IntervalReductions where
  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  infixr 4 _,_
  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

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

  ⊔ᵐ-zero : ∀ x → x ⊔ᵐ l ≡ l
  ⊔ᵐ-zero = law1 (λ x → x ⊔ᵐ l) (λ _ → l) refl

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

  -- primIMin: the unit is i1 and the absorbing element i0.
  min-right : I → I → I
  min-right e i0 = i0
  min-right e i1 = e
  min-right e (atom y) = e ∧ atom y
  min-right e (f ∧ g) = e ∧ (f ∧ g)
  min-right e (f ∨ g) = e ∧ (f ∨ g)
  min-right e (~ f) = e ∧ ~ f

  min-step : I → I → I
  min-step i0 f = i0
  min-step i1 f = f
  min-step (atom x) f = min-right (atom x) f
  min-step (e ∧ e′) f = min-right (e ∧ e′) f
  min-step (e ∨ e′) f = min-right (e ∨ e′) f
  min-step (~ e) f = min-right (~ e) f

  -- primIMax: the unit is i0 and the absorbing element i1.
  max-right : I → I → I
  max-right e i0 = e
  max-right e i1 = i1
  max-right e (atom y) = e ∨ atom y
  max-right e (f ∧ g) = e ∨ (f ∧ g)
  max-right e (f ∨ g) = e ∨ (f ∨ g)
  max-right e (~ f) = e ∨ ~ f

  max-step : I → I → I
  max-step i0 f = f
  max-step i1 f = i1
  max-step (atom x) f = max-right (atom x) f
  max-step (e ∧ e′) f = max-right (e ∧ e′) f
  max-step (e ∨ e′) f = max-right (e ∨ e′) f
  max-step (~ e) f = max-right (~ e) f

  -- primINeg.
  negate : I → I
  negate i0 = i1
  negate i1 = i0
  negate (atom x) = ~ atom x
  negate (e ∧ f) = ~ e ∨ ~ f
  negate (e ∨ f) = ~ e ∧ ~ f
  negate (~ e) = e

  min-right-sound : ∀ e f ρ → ⟦ min-right e f ⟧ ρ ≡ ⟦ e ⟧ ρ ⊓ᵐ ⟦ f ⟧ ρ
  min-right-sound e i0 ρ = sym (⊓ᵐ-zero (⟦ e ⟧ ρ))
  min-right-sound e i1 ρ = sym (⊓ᵐ-unit (⟦ e ⟧ ρ))
  min-right-sound e (atom y) ρ = refl
  min-right-sound e (f ∧ g) ρ = refl
  min-right-sound e (f ∨ g) ρ = refl
  min-right-sound e (~ f) ρ = refl

  min-sound : ∀ e f ρ → ⟦ min-step e f ⟧ ρ ≡ ⟦ e ⟧ ρ ⊓ᵐ ⟦ f ⟧ ρ
  min-sound i0 f ρ = refl
  min-sound i1 f ρ = refl
  min-sound (atom x) f ρ = min-right-sound (atom x) f ρ
  min-sound (e ∧ e′) f ρ = min-right-sound (e ∧ e′) f ρ
  min-sound (e ∨ e′) f ρ = min-right-sound (e ∨ e′) f ρ
  min-sound (~ e) f ρ = min-right-sound (~ e) f ρ

  max-right-sound : ∀ e f ρ → ⟦ max-right e f ⟧ ρ ≡ ⟦ e ⟧ ρ ⊔ᵐ ⟦ f ⟧ ρ
  max-right-sound e i0 ρ = sym (⊔ᵐ-unit (⟦ e ⟧ ρ))
  max-right-sound e i1 ρ = sym (⊔ᵐ-zero (⟦ e ⟧ ρ))
  max-right-sound e (atom y) ρ = refl
  max-right-sound e (f ∧ g) ρ = refl
  max-right-sound e (f ∨ g) ρ = refl
  max-right-sound e (~ f) ρ = refl

  max-sound : ∀ e f ρ → ⟦ max-step e f ⟧ ρ ≡ ⟦ e ⟧ ρ ⊔ᵐ ⟦ f ⟧ ρ
  max-sound i0 f ρ = refl
  max-sound i1 f ρ = refl
  max-sound (atom x) f ρ = max-right-sound (atom x) f ρ
  max-sound (e ∧ e′) f ρ = max-right-sound (e ∧ e′) f ρ
  max-sound (e ∨ e′) f ρ = max-right-sound (e ∨ e′) f ρ
  max-sound (~ e) f ρ = max-right-sound (~ e) f ρ

  negate-sound : ∀ e ρ → ⟦ negate e ⟧ ρ ≡ ¬ᵐ (⟦ e ⟧ ρ)
  negate-sound i0 ρ = refl
  negate-sound i1 ρ = refl
  negate-sound (atom x) ρ = refl
  negate-sound (e ∧ f) ρ = sym (¬-⊓ᵐ (⟦ e ⟧ ρ) (⟦ f ⟧ ρ))
  negate-sound (e ∨ f) ρ = sym (¬-⊔ᵐ (⟦ e ⟧ ρ) (⟦ f ⟧ ρ))
  negate-sound (~ e) ρ = sym (¬-¬ (⟦ e ⟧ ρ))

  -- Without endpoint constants an expression is never i0 or i1.
  data Free : I → Set where
    free-atom : ∀ {x} → Free (atom x)
    free-∧ : ∀ {e f} → Free e → Free f → Free (e ∧ f)
    free-∨ : ∀ {e f} → Free e → Free f → Free (e ∨ f)
    free-~ : ∀ {e} → Free e → Free (~ e)

  halfway : ℕ → M
  halfway _ = a

  stays-halfway : ∀ {e} → Free e → ⟦ e ⟧ halfway ≡ a
  stays-halfway free-atom = refl
  stays-halfway (free-∧ p q) rewrite stays-halfway p | stays-halfway q = refl
  stays-halfway (free-∨ p q) rewrite stays-halfway p | stays-halfway q = refl
  stays-halfway (free-~ p) rewrite stays-halfway p = refl

  data Empty : Set where

  a-not-o : a ≡ o → Empty
  a-not-o ()

  a-not-l : a ≡ l → Empty
  a-not-l ()

  no-endpoint : ∀ {e} → Free e →
    ((∀ ρ → ⟦ e ⟧ ρ ≡ o) → Empty) × ((∀ ρ → ⟦ e ⟧ ρ ≡ l) → Empty)
  no-endpoint p =
    (λ z → a-not-o (trans (sym (stays-halfway p)) (z halfway))) ,
    (λ u → a-not-l (trans (sym (stays-halfway p)) (u halfway)))

  -- Evaluated: i ∧ i1 reduces to i, i ∨ i1 to i1, and ~ (i ∧ j) to ~ i ∨ ~ j.
  _ : min-step (atom 0) i1 ≡ atom 0
  _ = refl

  _ : max-step (atom 0) i1 ≡ i1
  _ = refl

  _ : negate (atom 0 ∧ atom 1) ≡ ~ atom 0 ∨ ~ atom 1
  _ = refl

-- Face constraints of `--cubical`. A point of the cube places each
-- interval variable at 0, at 1, or strictly inside. A face formula built
-- from `i = 0`, `i = 1`, ∧ and ∨ holds at some points. A partial element
-- on a face gives a value at each point where it holds. A system of
-- partial elements glues into one element on the disjunction of its
-- faces exactly when its branches agree where their faces overlap.
module FaceSystems where
  open import Agda.Builtin.Unit using (⊤; tt)

  data Empty : Set where

  data Position : Set where
    at0 at1 inside : Position

  Point : Set
  Point = ℕ → Position

  data Face : Set where
    _=0 _=1 : ℕ → Face
    never : Face
    _∧ᶠ_ _∨ᶠ_ : Face → Face → Face

  and or : Bool → Bool → Bool
  and true b = b
  and false _ = false
  or true _ = true
  or false b = b

  is0 is1 : Position → Bool
  is0 at0 = true
  is0 _ = false
  is1 at1 = true
  is1 _ = false

  holds : Point → Face → Bool
  holds p (i =0) = is0 (p i)
  holds p (i =1) = is1 (p i)
  holds p never = false
  holds p (φ ∧ᶠ ψ) = and (holds p φ) (holds p ψ)
  holds p (φ ∨ᶠ ψ) = or (holds p φ) (holds p ψ)

  -- Evidence that a formula holds. Any two proofs are equal by eta, as
  -- with IsOne.
  T : Bool → Set
  T true = ⊤
  T false = Empty

  Partial : Face → Set → Set
  Partial φ A = (p : Point) → T (holds p φ) → A

  record Branch (A : Set) : Set where
    constructor _↦_
    field
      face : Face
      element : Partial face A

  open Branch using (face; element)

  -- Two branches agree where both faces hold.
  Agree : {A : Set} → Branch A → Branch A → Set
  Agree b c = ∀ p (x : T (holds p (face b))) (y : T (holds p (face c))) → element b p x ≡ element c p y

  data Every {A : Set} (P : Branch A → Set) : List (Branch A) → Set where
    [] : Every P []
    _∷_ : ∀ {b bs} → P b → Every P bs → Every P (b ∷ bs)

  -- Every pair of branches agrees on its overlap.
  data Coherent {A : Set} : List (Branch A) → Set where
    [] : Coherent []
    _∷_ : ∀ {b bs} → Every (Agree b) bs → Coherent bs → Coherent (b ∷ bs)

  data _∈_ {A : Set} (b : Branch A) : List (Branch A) → Set where
    here : ∀ {bs} → b ∈ (b ∷ bs)
    there : ∀ {c bs} → b ∈ bs → b ∈ (c ∷ bs)

  domain : {A : Set} → List (Branch A) → Face
  domain [] = never
  domain (b ∷ bs) = face b ∨ᶠ domain bs

  pick : {A : Set} (c d : Bool) → (T c → A) → (T d → A) → T (or c d) → A
  pick true _ f _ _ = f tt
  pick false _ _ g y = g y

  -- The element on the disjunction: the first branch whose face holds.
  glue : {A : Set} (bs : List (Branch A)) → Partial (domain bs) A
  glue [] _ ()
  glue (b ∷ bs) p = pick (holds p (face b)) (holds p (domain bs)) (element b p) (glue bs p)

  absurd : {B : Set} → Empty → B
  absurd ()

  pick-left : {A : Set} (c d : Bool) (f : T c → A) (g : T d → A) (x : T c) (y : T (or c d)) →
    pick c d f g y ≡ f x
  pick-left true _ _ _ _ _ = refl
  pick-left false _ _ _ () _

  pick-cases : {A : Set} (c d : Bool) (f : T c → A) (g : T d → A) (y : T (or c d)) {r : A} →
    (∀ t → f t ≡ r) → (∀ z → g z ≡ r) → pick c d f g y ≡ r
  pick-cases true _ _ _ _ left _ = left tt
  pick-cases false _ _ _ y _ right = right y

  lookup-agree : {A : Set} {b c : Branch A} {bs : List (Branch A)} → Every (Agree c) bs → b ∈ bs → Agree c b
  lookup-agree (a ∷ _) here = a
  lookup-agree {c = c} (_ ∷ as) (there m) = lookup-agree {c = c} as m

  -- A coherent system glues to an element that restricts to each branch
  -- on its own face.
  restricts : {A : Set} {bs : List (Branch A)} {b : Branch A} → Coherent bs → b ∈ bs →
    ∀ p (x : T (holds p (face b))) (y : T (holds p (domain bs))) → glue bs p y ≡ element b p x
  restricts {b = b} _ here p x y = pick-left (holds p (face b)) _ (element b p) _ x y
  restricts {bs = c ∷ bs} {b} (agree ∷ coherent) (there m) p x y =
    pick-cases (holds p (face c)) (holds p (domain bs)) (element c p) (glue bs p) y
      (λ t → lookup-agree {c = c} agree m p t x)
      (λ z → restricts coherent m p x z)

  -- Branches on disjoint faces always agree.
  Disjoint : Face → Face → Set
  Disjoint φ ψ = ∀ p → T (holds p φ) → T (holds p ψ) → Empty

  disjoint-agree : {A : Set} (b c : Branch A) → Disjoint (face b) (face c) → Agree b c
  disjoint-agree _ _ apart p x y = absurd (apart p x y)

  ends-apart : ∀ i → Disjoint (i =0) (i =1)
  ends-apart i p x y with p i
  ends-apart i p x () | at0
  ends-apart i p () y | at1
  ends-apart i p () y | inside

  -- The boundary of a path from a to b is the system [i = 0 ↦ a, i = 1 ↦ b].
  -- It is coherent for every a and b.
  boundary : {A : Set} → ℕ → A → A → List (Branch A)
  boundary i a b = ((i =0) ↦ λ _ _ → a) ∷ ((i =1) ↦ λ _ _ → b) ∷ []

  boundary-coherent : {A : Set} (i : ℕ) (a b : A) → Coherent (boundary i a b)
  boundary-coherent i a b =
    (disjoint-agree ((i =0) ↦ λ _ _ → a) ((i =1) ↦ λ _ _ → b) (ends-apart i) ∷ []) ∷ ([] ∷ [])

  -- A path with its endpoints. A neutral path applied to an endpoint
  -- reduces to that endpoint, and a path lambda is checked against them.
  record Path {A : Set} (a b : A) : Set where
    field
      at : Position → A
      left : at at0 ≡ a
      right : at at1 ≡ b

  -- Both reductions agree: on the boundary of i, applying the path is
  -- the glued boundary system.
  path-boundary : {A : Set} {a b : A} (path : Path a b) (i : ℕ) (p : Point)
    (y : T (holds p (domain (boundary i a b)))) → glue (boundary i a b) p y ≡ Path.at path (p i)
  path-boundary {a = a} {b} path i p y = go (p i) y
    where
      flip : ∀ {B : Set} {x z : B} → x ≡ z → z ≡ x
      flip refl = refl

      go : (q : Position) (y : T (or (is0 q) (or (is1 q) false))) →
        pick (is0 q) (or (is1 q) false) (λ _ → a) (pick (is1 q) false (λ _ → b) (glue [] p)) y ≡
          Path.at path q
      go at0 _ = flip (Path.left path)
      go at1 _ = flip (Path.right path)
      go inside ()

  -- [i = 1 ↦ true, j = 1 ↦ false] disagrees at i = j = 1, where the
  -- glued element can match only one branch.
  corner : List (Branch Bool)
  corner = ((0 =1) ↦ λ _ _ → true) ∷ ((1 =1) ↦ λ _ _ → false) ∷ []

  both-one : Point
  both-one _ = at1

  corner-first : glue corner both-one tt ≡ true
  corner-first = refl

  true≢false : true ≡ false → Empty
  true≢false ()

  corner-incoherent : Coherent corner → Empty
  corner-incoherent ((agree ∷ []) ∷ _) = true≢false (agree both-one tt tt)

------------------------------------------------------------------------
-- Systems written as clauses, and the primPOr chain they compute to

-- The cubical lane elaborates a system `λ { ψ₁ → t₁ ; … ; ψₙ → tₙ }` whose
-- faces ψₖ are conjunctions of literals `x = i0` and `x = i1` on interval
-- variables. It checks every pair of clauses whose combined literals are
-- consistent, builds the right-nested chain `primPOr ψ₁ (ψ₂ ∨ …) t₁ rest`,
-- and compares an unapplied `primPOr` with another value face by face, over
-- the consistent conjunctions of each side's disjunctive normal form. This
-- module states those steps over `FaceSystems` and proves:
--
-- * `checked-coherent`: agreement on every consistent pair of clauses makes
--   the system `Coherent`.
-- * `por-*`: `por`, read pointwise, follows all four reductions of
--   `primPOr`; the reduction at `j = i1` needs the two sides to agree.
-- * `chain-glue`: the right-nested chain equals `glue`.
-- * `dnf-sound`, `dnf-complete`: a face holds at a point exactly when one
--   of the conjunctions of its normal form does.
-- * `facewise-sound`, `facewise-complete`: the face-wise comparison of
--   `por φ ψ u v` with `w` succeeds exactly when the two are equal as
--   partial elements; completeness needs u and v to agree on the overlap.
--
-- Bodies are modeled by their values at points. "Convertible under the
-- combined assignment" is read as equal at every point that satisfies the
-- literals, which conversion implies if it is sound for this reading.
module FaceClauses where
  open FaceSystems using
    (Empty; at0; at1; inside; Point; Face; _=0; _=1; never; _∧ᶠ_; _∨ᶠ_; and; or; is0; is1
    ; holds; T; Partial; Branch; Agree; Every; Coherent; here; there; domain; pick; glue
    ; absurd; pick-left; _↦_; []; _∷_; _∈_)
  open Branch using (face; element)
  open import Agda.Builtin.Unit using (⊤; tt)
  open import Agda.Builtin.Nat using (_==_)

  infixr 4 _,_
  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  data Lit : Set where
    lo hi : ℕ → Lit

  lit : Lit → Face
  lit (lo i) = i =0
  lit (hi i) = i =1

  sat : Point → List Lit → Bool
  sat p [] = true
  sat p (l ∷ ls) = and (holds p (lit l)) (sat p ls)

  -- A clause's face is a non-empty conjunction.
  conj : Lit → List Lit → Face
  conj l [] = lit l
  conj l (m ∷ ms) = lit l ∧ᶠ conj m ms

  _++_ : {A : Set} → List A → List A → List A
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  and-true : ∀ b → and b true ≡ b
  and-true true = refl
  and-true false = refl

  conj-sat : ∀ p l ls → holds p (conj l ls) ≡ sat p (l ∷ ls)
  conj-sat p l [] = sym (and-true (holds p (lit l)))
  conj-sat p l (m ∷ ms) with conj-sat p m ms
  ... | q rewrite q = refl

  and-assoc : ∀ a b c → and (and a b) c ≡ and a (and b c)
  and-assoc true b c = refl
  and-assoc false b c = refl

  sat-++ : ∀ p xs ys → sat p (xs ++ ys) ≡ and (sat p xs) (sat p ys)
  sat-++ p [] ys = refl
  sat-++ p (l ∷ ls) ys rewrite sat-++ p ls ys =
    sym (and-assoc (holds p (lit l)) (sat p ls) (sat p ys))

  and-left : ∀ a b → and a b ≡ true → a ≡ true
  and-left true b _ = refl
  and-left false b ()

  and-right : ∀ a b → and a b ≡ true → b ≡ true
  and-right true b q = q
  and-right false b ()

  both : ∀ {a b} → a ≡ true → b ≡ true → and a b ≡ true
  both refl refl = refl

  -- Two literals clash when they put one variable at both ends.
  not : Bool → Bool
  not true = false
  not false = true

  clash : Lit → Lit → Bool
  clash (lo i) (hi j) = i == j
  clash (hi i) (lo j) = i == j
  clash _ _ = false

  clashes : Lit → List Lit → Bool
  clashes l [] = false
  clashes l (m ∷ ms) = or (clash l m) (clashes l ms)

  consistent : List Lit → Bool
  consistent [] = true
  consistent (l ∷ ls) = and (not (clashes l ls)) (consistent ls)

  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero _ = refl
  ==-sound zero (suc n) ()
  ==-sound (suc m) zero ()
  ==-sound (suc m) (suc n) q with ==-sound m n q
  ... | refl = refl

  T-true : ∀ b → T b → b ≡ true
  T-true true _ = refl
  T-true false ()

  true-T : ∀ {b} → b ≡ true → T b
  true-T refl = tt

  ends-differ : ∀ q → is0 q ≡ true → is1 q ≡ true → Empty
  ends-differ at0 a ()
  ends-differ at1 () b
  ends-differ inside () b

  -- Literals that hold together do not clash.
  no-clash : ∀ p l m → holds p (lit l) ≡ true → holds p (lit m) ≡ true → clash l m ≡ false
  no-clash p (lo i) (lo j) a b = refl
  no-clash p (hi i) (hi j) a b = refl
  no-clash p (lo i) (hi j) a b with i == j in e
  ... | false = refl
  ... | true with ==-sound i j e
  ...   | refl = absurd (ends-differ (p i) a b)
  no-clash p (hi i) (lo j) a b with i == j in e
  ... | false = refl
  ... | true with ==-sound i j e
  ...   | refl = absurd (ends-differ (p i) b a)

  or-false : ∀ {a b} → a ≡ false → b ≡ false → or a b ≡ false
  or-false refl refl = refl

  no-clashes : ∀ p l ms → holds p (lit l) ≡ true → sat p ms ≡ true → clashes l ms ≡ false
  no-clashes p l [] _ _ = refl
  no-clashes p l (m ∷ ms) a s =
    or-false (no-clash p l m a (and-left _ _ s)) (no-clashes p l ms a (and-right _ _ s))

  not-false : ∀ {b} → b ≡ false → not b ≡ true
  not-false refl = refl

  -- A satisfiable conjunction is consistent, so skipping the inconsistent
  -- pairs skips only empty overlaps.
  sat-consistent : ∀ p σ → sat p σ ≡ true → consistent σ ≡ true
  sat-consistent p [] _ = refl
  sat-consistent p (l ∷ ls) s =
    both (not-false (no-clashes p l ls (and-left _ _ s) (and-right _ _ s)))
         (sat-consistent p ls (and-right _ _ s))

  ----------------------------------------------------------------------
  -- (a) Agreement on consistent pairs of clauses makes a system coherent

  record Clause (A : Set) : Set where
    constructor clause
    field
      first : Lit
      rest : List Lit
      body : Point → A

  open Clause using (first; rest; body)

  lits : {A : Set} → Clause A → List Lit
  lits c = first c ∷ rest c

  branch : {A : Set} → Clause A → Branch A
  branch c = conj (first c) (rest c) ↦ λ p _ → body c p

  branches : {A : Set} → List (Clause A) → List (Branch A)
  branches [] = []
  branches (c ∷ cs) = branch c ∷ branches cs

  -- The check: where the combined literals are consistent, the bodies are
  -- equal under them.
  Compatible : {A : Set} → Clause A → Clause A → Set
  Compatible c d = consistent (lits c ++ lits d) ≡ true →
    ∀ p → sat p (lits c ++ lits d) ≡ true → body c p ≡ body d p

  data EveryClause {A : Set} (P : Clause A → Set) : List (Clause A) → Set where
    [] : EveryClause P []
    _∷_ : ∀ {c cs} → P c → EveryClause P cs → EveryClause P (c ∷ cs)

  data Checked {A : Set} : List (Clause A) → Set where
    [] : Checked []
    _∷_ : ∀ {c cs} → EveryClause (Compatible c) cs → Checked cs → Checked (c ∷ cs)

  clause-sat : ∀ {A} (c : Clause A) p → T (holds p (face (branch c))) → sat p (lits c) ≡ true
  clause-sat c p x rewrite sym (conj-sat p (first c) (rest c)) = T-true _ x

  compatible-agree : ∀ {A} (c d : Clause A) → Compatible c d → Agree (branch c) (branch d)
  compatible-agree c d k p x y =
    k (sat-consistent p (lits c ++ lits d) s) p s
    where
    s : sat p (lits c ++ lits d) ≡ true
    s rewrite sat-++ p (lits c) (lits d) = both (clause-sat c p x) (clause-sat d p y)

  every-agree : ∀ {A} (c : Clause A) cs → EveryClause (Compatible c) cs →
                Every (Agree (branch c)) (branches cs)
  every-agree c [] [] = []
  every-agree c (d ∷ ds) (k ∷ ks) = compatible-agree c d k ∷ every-agree c ds ks

  checked-coherent : ∀ {A} {cs : List (Clause A)} → Checked cs → Coherent (branches cs)
  checked-coherent {cs = []} [] = []
  checked-coherent {cs = c ∷ cs} (ks ∷ rest) = every-agree c cs ks ∷ checked-coherent rest

  ----------------------------------------------------------------------
  -- (b) The primPOr chain equals glue

  -- Proofs of a face are unique.
  T-unique : ∀ {A : Set} d (g : T d → A) (y z : T d) → g y ≡ g z
  T-unique true g tt tt = refl
  T-unique false g ()

  pick-right : {A : Set} (c d : Bool) (f : T c → A) (g : T d → A) → c ≡ false →
    ∀ (z : T d) y → pick c d f g y ≡ g z
  pick-right false d f g refl z y = T-unique d g y z

  pick-agree : {A : Set} (c d : Bool) (f : T c → A) (g : T d → A) → (∀ x z → f x ≡ g z) →
    ∀ (z : T d) y → pick c d f g y ≡ g z
  pick-agree true d f g agree z y = agree tt z
  pick-agree false d f g agree z y = T-unique d g y z

  -- `primPOr φ ψ u v` at a point: u where φ holds, v elsewhere.
  por : {A : Set} (φ ψ : Face) → Partial φ A → Partial ψ A → Partial (φ ∨ᶠ ψ) A
  por φ ψ u v p = pick (holds p φ) (holds p ψ) (u p) (v p)

  -- The reductions of primPOr, read at a point: u if φ = i1, v if φ = i0,
  -- u if ψ = i0, and v if ψ = i1 when u and v agree there.
  por-φ1 : ∀ {A} φ ψ (u : Partial φ A) v p (x : T (holds p φ)) y → por φ ψ u v p y ≡ u p x
  por-φ1 φ ψ u v p x y = pick-left (holds p φ) (holds p ψ) (u p) (v p) x y

  por-φ0 : ∀ {A} φ ψ (u : Partial φ A) v p → holds p φ ≡ false →
           ∀ (z : T (holds p ψ)) y → por φ ψ u v p y ≡ v p z
  por-φ0 φ ψ u v p f z y = pick-right (holds p φ) (holds p ψ) (u p) (v p) f z y

  -- Observe the selected partial element at the same point.
  project-φ1 : ∀ {A B : Set} (project : A → B) φ ψ (u : Partial φ A) v p
               (x : T (holds p φ)) y → project (por φ ψ u v p y) ≡ project (u p x)
  project-φ1 project φ ψ u v p x y rewrite por-φ1 φ ψ u v p x y = refl

  project-φ0 : ∀ {A B : Set} (project : A → B) φ ψ (u : Partial φ A) v p →
               holds p φ ≡ false → ∀ (z : T (holds p ψ)) y →
               project (por φ ψ u v p y) ≡ project (v p z)
  project-φ0 project φ ψ u v p f z y rewrite por-φ0 φ ψ u v p f z y = refl

  only-left : ∀ a b → b ≡ false → T (or a b) → T a
  only-left true b _ _ = tt
  only-left false b refl ()

  por-ψ0 : ∀ {A} φ ψ (u : Partial φ A) v p (f : holds p ψ ≡ false)
           (y : T (holds p (φ ∨ᶠ ψ))) →
           por φ ψ u v p y ≡ u p (only-left (holds p φ) (holds p ψ) f y)
  por-ψ0 φ ψ u v p f y = por-φ1 φ ψ u v p (only-left (holds p φ) (holds p ψ) f y) y

  por-ψ1 : ∀ {A} φ ψ (u : Partial φ A) (v : Partial ψ A) p →
           (∀ x z → u p x ≡ v p z) → ∀ (z : T (holds p ψ)) y → por φ ψ u v p y ≡ v p z
  por-ψ1 φ ψ u v p agree z y = pick-agree (holds p φ) (holds p ψ) (u p) (v p) agree z y

  -- The chain's face is the disjunction of its clauses' faces.
  disj : {A : Set} → Branch A → List (Branch A) → Face
  disj b [] = face b
  disj b (c ∷ cs) = face b ∨ᶠ disj c cs

  chain : {A : Set} (b : Branch A) (bs : List (Branch A)) → Partial (disj b bs) A
  chain b [] = element b
  chain b (c ∷ cs) = por (face b) (disj c cs) (element b) (chain c cs)

  pick-last : {A : Set} (c : Bool) (f : T c → A) (g : T false → A) (y : T c) (y′ : T (or c false)) →
    f y ≡ pick c false f g y′
  pick-last true f g y y′ = refl
  pick-last false f g () y′

  pick-cong : {A : Set} (c d d′ : Bool) (f : T c → A) (g : T d → A) (g′ : T d′ → A) →
    (∀ z z′ → g z ≡ g′ z′) → ∀ y y′ → pick c d f g y ≡ pick c d′ f g′ y′
  pick-cong true d d′ f g g′ _ y y′ = refl
  pick-cong false d d′ f g g′ same y y′ = same y y′

  chain-glue : ∀ {A} (b : Branch A) bs p (y : T (holds p (disj b bs))) (y′ : T (holds p (domain (b ∷ bs)))) →
               chain b bs p y ≡ glue (b ∷ bs) p y′
  chain-glue b [] p y y′ = pick-last (holds p (face b)) (element b p) (glue [] p) y y′
  chain-glue b (c ∷ cs) p y y′ =
    pick-cong (holds p (face b)) (holds p (disj c cs)) (holds p (domain (c ∷ cs)))
      (element b p) (chain c cs p) (glue (c ∷ cs) p) (chain-glue c cs p) y y′

  ----------------------------------------------------------------------
  -- (c) Face-wise comparison of primPOr

  -- The disjunctive normal form of a face: a list of conjunctions of
  -- literals. Its atoms are literals on variables, so it is exact.
  prefix : List Lit → List (List Lit) → List (List Lit)
  prefix σ [] = []
  prefix σ (τ ∷ τs) = (σ ++ τ) ∷ prefix σ τs

  products : List (List Lit) → List (List Lit) → List (List Lit)
  products [] τs = []
  products (σ ∷ σs) τs = prefix σ τs ++ products σs τs

  dnf : Face → List (List Lit)
  dnf (i =0) = (lo i ∷ []) ∷ []
  dnf (i =1) = (hi i ∷ []) ∷ []
  dnf never = []
  dnf (φ ∧ᶠ ψ) = products (dnf φ) (dnf ψ)
  dnf (φ ∨ᶠ ψ) = dnf φ ++ dnf ψ

  data _∈ˡ_ (σ : List Lit) : List (List Lit) → Set where
    here : ∀ {σs} → σ ∈ˡ (σ ∷ σs)
    there : ∀ {τ σs} → σ ∈ˡ σs → σ ∈ˡ (τ ∷ σs)

  -- Some conjunction of the list holds at p.
  record Witness (p : Point) (σs : List (List Lit)) : Set where
    constructor witness
    field
      σ : List Lit
      member : σ ∈ˡ σs
      holds-at : sat p σ ≡ true

  ∈-left : ∀ {σ} σs {τs} → σ ∈ˡ σs → σ ∈ˡ (σs ++ τs)
  ∈-left (_ ∷ σs) here = here
  ∈-left (_ ∷ σs) (there m) = there (∈-left σs m)

  ∈-right : ∀ {σ} σs {τs} → σ ∈ˡ τs → σ ∈ˡ (σs ++ τs)
  ∈-right [] m = m
  ∈-right (_ ∷ σs) m = there (∈-right σs m)

  data Either (A B : Set) : Set where
    left : A → Either A B
    right : B → Either A B

  ∈-split : ∀ {σ} σs {τs} → σ ∈ˡ (σs ++ τs) → Either (σ ∈ˡ σs) (σ ∈ˡ τs)
  ∈-split [] m = right m
  ∈-split (_ ∷ σs) here = left here
  ∈-split (_ ∷ σs) (there m) with ∈-split σs m
  ... | left n = left (there n)
  ... | right n = right n

  witness-left : ∀ {p} σs {τs} → Witness p σs → Witness p (σs ++ τs)
  witness-left σs (witness σ m s) = witness σ (∈-left σs m) s

  witness-right : ∀ {p} σs {τs} → Witness p τs → Witness p (σs ++ τs)
  witness-right σs (witness σ m s) = witness σ (∈-right σs m) s

  witness-prefix : ∀ {p σ} τs → sat p σ ≡ true → Witness p τs → Witness p (prefix σ τs)
  witness-prefix {p} {σ} (τ ∷ τs) s (witness τ here t) =
    witness (σ ++ τ) here (trans (sat-++ p σ τ) (both s t))
  witness-prefix (_ ∷ τs) s (witness τ (there m) t) with witness-prefix τs s (witness τ m t)
  ... | witness υ n u = witness υ (there n) u

  witness-products : ∀ {p} σs τs → Witness p σs → Witness p τs → Witness p (products σs τs)
  witness-products (σ ∷ σs) τs (witness σ here s) w = witness-left (prefix σ τs) (witness-prefix τs s w)
  witness-products (σ ∷ σs) τs (witness υ (there m) s) w =
    witness-right (prefix σ τs) (witness-products σs τs (witness υ m s) w)

  -- What a conjunction of a product is made of.
  record Halves (p : Point) (σs τs : List (List Lit)) : Set where
    constructor halves
    field
      first-half : Witness p σs
      second-half : Witness p τs

  prefix-halves : ∀ {p σ υ} τs → υ ∈ˡ prefix σ τs → sat p υ ≡ true →
                  (sat p σ ≡ true) × Witness p τs
  prefix-halves {p} {σ} (τ ∷ τs) here s rewrite sat-++ p σ τ =
    and-left _ _ s , witness τ here (and-right _ _ s)
  prefix-halves (τ ∷ τs) (there m) s with prefix-halves τs m s
  ... | a , witness υ n t = a , witness υ (there n) t

  product-halves : ∀ {p υ} σs τs → υ ∈ˡ products σs τs → sat p υ ≡ true → Halves p σs τs
  product-halves (σ ∷ σs) τs m s with ∈-split (prefix σ τs) m
  ... | left n with prefix-halves τs n s
  ...   | a , w = halves (witness σ here a) w
  product-halves (σ ∷ σs) τs m s | right n with product-halves σs τs n s
  ...   | halves (witness υ k a) w = halves (witness υ (there k) a) w

  or-either : ∀ a b → or a b ≡ true → Either (a ≡ true) (b ≡ true)
  or-either true b _ = left refl
  or-either false b q = right q

  or-left : ∀ {a} b → a ≡ true → or a b ≡ true
  or-left b refl = refl

  or-right : ∀ a {b} → b ≡ true → or a b ≡ true
  or-right true _ = refl
  or-right false q = q

  dnf-complete : ∀ φ p → holds p φ ≡ true → Witness p (dnf φ)
  dnf-complete (i =0) p q = witness (lo i ∷ []) here (trans (and-true _) q)
  dnf-complete (i =1) p q = witness (hi i ∷ []) here (trans (and-true _) q)
  dnf-complete never p ()
  dnf-complete (φ ∧ᶠ ψ) p q =
    witness-products (dnf φ) (dnf ψ)
      (dnf-complete φ p (and-left _ _ q)) (dnf-complete ψ p (and-right _ _ q))
  dnf-complete (φ ∨ᶠ ψ) p q with or-either (holds p φ) (holds p ψ) q
  ... | left a = witness-left (dnf φ) (dnf-complete φ p a)
  ... | right b = witness-right (dnf φ) (dnf-complete ψ p b)

  dnf-sound : ∀ φ p {σ} → σ ∈ˡ dnf φ → sat p σ ≡ true → holds p φ ≡ true
  dnf-sound (i =0) p here s = trans (sym (and-true _)) s
  dnf-sound (i =0) p (there ()) s
  dnf-sound (i =1) p here s = trans (sym (and-true _)) s
  dnf-sound (i =1) p (there ()) s
  dnf-sound never p () s
  dnf-sound (φ ∧ᶠ ψ) p m s with product-halves (dnf φ) (dnf ψ) m s
  ... | halves (witness _ a x) (witness _ b y) = both (dnf-sound φ p a x) (dnf-sound ψ p b y)
  dnf-sound (φ ∨ᶠ ψ) p m s with ∈-split (dnf φ) m
  ... | left a = or-left (holds p ψ) (dnf-sound φ p a s)
  ... | right b = or-right (holds p φ) (dnf-sound ψ p b s)

  -- Equality of partial elements on φ ∨ ψ.
  SameOn : {A : Set} (φ : Face) → Partial φ A → Partial φ A → Set
  SameOn φ w w′ = ∀ p (y : T (holds p φ)) → w p y ≡ w′ p y

  -- The comparison: for each consistent conjunction σ of φ's normal form,
  -- w and u agree under σ; then the same for ψ and v. Proofs of a face
  -- are unique, so quantifying over them is applying to the canonical one.
  Side : {A : Set} (φ ψ χ : Face) → Partial (φ ∨ᶠ ψ) A → Partial χ A → Set
  Side φ ψ χ w s = ∀ σ → σ ∈ˡ dnf χ → consistent σ ≡ true → ∀ p → sat p σ ≡ true →
    ∀ (x : T (holds p χ)) (y : T (holds p (φ ∨ᶠ ψ))) → w p y ≡ s p x

  Facewise : {A : Set} (φ ψ : Face) → Partial φ A → Partial ψ A → Partial (φ ∨ᶠ ψ) A → Set
  Facewise φ ψ u v w = Side φ ψ φ w u × Side φ ψ ψ w v

  facewise-sound : ∀ {A} φ ψ (u : Partial φ A) v w → Facewise φ ψ u v w →
                   SameOn (φ ∨ᶠ ψ) (por φ ψ u v) w
  facewise-sound φ ψ u v w (on-φ , on-ψ) p y = by-cases (holds p φ) refl
    where
    right-holds : ∀ a b → a ≡ false → or a b ≡ true → b ≡ true
    right-holds false b refl q = q

    by-cases : ∀ c → holds p φ ≡ c → por φ ψ u v p y ≡ w p y
    by-cases true e with dnf-complete φ p e
    ... | witness σ m s =
      trans (por-φ1 φ ψ u v p (true-T e) y)
        (sym (on-φ σ m (sat-consistent p σ s) p s (true-T e) y))
    by-cases false e with right-holds (holds p φ) (holds p ψ) e (T-true _ y)
    ... | r with dnf-complete ψ p r
    ...   | witness σ m s =
      trans (por-φ0 φ ψ u v p e (true-T r) y)
        (sym (on-ψ σ m (sat-consistent p σ s) p s (true-T r) y))

  -- u and v agree where both faces hold.
  AgreeOn : {A : Set} (φ ψ : Face) → Partial φ A → Partial ψ A → Set
  AgreeOn φ ψ u v = ∀ p (x : T (holds p φ)) (z : T (holds p ψ)) → u p x ≡ v p z

  facewise-complete : ∀ {A} φ ψ (u : Partial φ A) v w → AgreeOn φ ψ u v →
                      SameOn (φ ∨ᶠ ψ) (por φ ψ u v) w → Facewise φ ψ u v w
  facewise-complete φ ψ u v w agree same =
    (λ σ m _ p s x y → trans (sym (same p y)) (por-φ1 φ ψ u v p x y)) ,
    (λ σ m _ p s z y → trans (sym (same p y)) (por-ψ1 φ ψ u v p (agree p) z y))

------------------------------------------------------------------------
-- Endpoint reduction of path application commutes with substitution

-- `p @ r`, with the endpoints x and y of p's type, is x at i0 and y at i1
-- whatever p is. It beta-reduces on a path lambda and is otherwise
-- neutral. Substituting an endpoint for an interval variable can turn a
-- beta redex `(λ k → b) @ n` into an endpoint redex `(λ k → b) @ i0`, so
-- reducing before or after the substitution gives b[k := i0] or x. The two
-- agree up to conversion exactly when the boundary checks hold.
--
-- Terms denote values in an environment that places each interval
-- variable (`val`); a path also denotes a line over positions (`line`).
-- `Γ` gives the lines of path variables. `WF` asks, at every application,
-- that the path's line meet the given endpoints (`Ends`: the boundary
-- check of a path lambda, or the typing of a path variable), and that the
-- argument's variable is not captured by the lambda's binders. The section
-- proves:
--
-- * `sub-val`, `sub-line`: substitution is updating the environment.
-- * `red-sound`: a reduction step keeps the denotation.
-- * `commute`: reducing then substituting an endpoint denotes the same as
--   substituting then reducing, for well-formed terms.
-- * `Unchecked`: without the boundary check, a lambda whose body is not x
--   at i0 makes the two orders denote different values.
--
-- Conversion is read as equal denotation; the model omits types, levels,
-- dependent lines, and functions waiting for their interval argument.
module PathEndpoints (V : Set) (Γ : ℕ → FaceSystems.Position → V) where
  open FaceSystems using (Position; at0; at1; inside; Empty; absurd)
  open import Agda.Builtin.Unit using (⊤; tt)
  open import Agda.Builtin.Nat using (_==_)

  infixr 4 _,_
  infixr 2 _×_
  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl

  data I : Set where
    i0 i1 : I
    var : ℕ → I

  data Tm : Set where
    pt : V → Tm
    pv : ℕ → Tm
    plam : ℕ → Tm → Tm
    app : Tm → Tm → Tm → I → Tm

  Env : Set
  Env = ℕ → Position

  choose : {A : Set} → Bool → A → A → A
  choose true a _ = a
  choose false _ b = b

  upd : Env → ℕ → Position → Env
  upd ρ k q n = choose (n == k) q (ρ n)

  pos : Env → I → Position
  pos ρ i0 = at0
  pos ρ i1 = at1
  pos ρ (var n) = ρ n

  val : Tm → Env → V
  line : Tm → Env → Position → V
  val (pt v) ρ = v
  val (pv n) ρ = Γ n inside
  val (plam k b) ρ = val b (upd ρ k inside)
  val (app x y p r) ρ = line p ρ (pos ρ r)
  line (pt v) ρ q = v
  line (pv n) ρ q = Γ n q
  line (plam k b) ρ q = val b (upd ρ k q)
  line (app x y p r) ρ q = line p ρ (pos ρ r)

  -- Denotations depend on the environment pointwise.
  _≈_ : Env → Env → Set
  ρ ≈ ρ′ = ∀ n → ρ n ≡ ρ′ n

  choose-cong : {A : Set} (b : Bool) (a : A) {c d : A} → c ≡ d → choose b a c ≡ choose b a d
  choose-cong b a refl = refl

  upd-ext : ∀ {ρ ρ′} k q → ρ ≈ ρ′ → upd ρ k q ≈ upd ρ′ k q
  upd-ext k q e n = choose-cong (n == k) q (e n)

  pos-ext : ∀ {ρ ρ′} r → ρ ≈ ρ′ → pos ρ r ≡ pos ρ′ r
  pos-ext i0 e = refl
  pos-ext i1 e = refl
  pos-ext (var n) e = e n

  val-ext : ∀ t {ρ ρ′} → ρ ≈ ρ′ → val t ρ ≡ val t ρ′
  line-ext : ∀ t {ρ ρ′} q → ρ ≈ ρ′ → line t ρ q ≡ line t ρ′ q
  val-ext (pt v) e = refl
  val-ext (pv n) e = refl
  val-ext (plam k b) e = val-ext b (upd-ext k inside e)
  val-ext (app x y p r) {ρ} {ρ′} e =
    trans (cong (line p ρ) (pos-ext r e)) (line-ext p (pos ρ′ r) e)
  line-ext (pt v) q e = refl
  line-ext (pv n) q e = refl
  line-ext (plam k b) q e = val-ext b (upd-ext k q e)
  line-ext (app x y p r) {ρ} {ρ′} q e =
    trans (cong (line p ρ) (pos-ext r e)) (line-ext p (pos ρ′ r) e)

  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero _ = refl
  ==-sound zero (suc n) ()
  ==-sound (suc m) zero ()
  ==-sound (suc m) (suc n) q = cong suc (==-sound m n q)

  ==-sym : ∀ m n → (m == n) ≡ (n == m)
  ==-sym zero zero = refl
  ==-sym zero (suc n) = refl
  ==-sym (suc m) zero = refl
  ==-sym (suc m) (suc n) = ==-sym m n

  -- Updating a variable twice keeps the second value.
  upd-twice : ∀ ρ n a b → upd (upd ρ n a) n b ≈ upd ρ n b
  upd-twice ρ n a b m with m == n
  ... | true = refl
  ... | false = refl

  -- Updates of different variables commute.
  upd-swap : ∀ ρ n k a b → (k == n) ≡ false → upd (upd ρ n a) k b ≈ upd (upd ρ k b) n a
  upd-swap ρ n k a b d m with m == k in mk | m == n in mn
  ... | true | true with ==-sound m k mk | ==-sound m n mn
  ...   | refl | refl with trans (sym (==-refl m)) d
  ...     | ()
  upd-swap ρ n k a b d m | true | false = refl
  upd-swap ρ n k a b d m | false | true = refl
  upd-swap ρ n k a b d m | false | false = refl

  ----------------------------------------------------------------------
  -- Substitution of an interval variable

  isub : ℕ → I → I → I
  isub n e i0 = i0
  isub n e i1 = i1
  isub n e (var m) = choose (m == n) e (var m)

  sub : ℕ → I → Tm → Tm
  sub n e (pt v) = pt v
  sub n e (pv m) = pv m
  sub n e (plam k b) = choose (k == n) (plam k b) (plam k (sub n e b))
  sub n e (app x y p r) = app (sub n e x) (sub n e y) (sub n e p) (isub n e r)

  or : Bool → Bool → Bool
  or true _ = true
  or false b = b

  binds : ℕ → Tm → Bool
  binds m (pt v) = false
  binds m (pv n) = false
  binds m (plam k b) = or (k == m) (binds m b)
  binds m (app x y p r) = or (binds m x) (or (binds m y) (binds m p))

  -- The argument's variable, if any, is not bound inside the term.
  Free : I → Tm → Set
  Free (var m) t = binds m t ≡ false
  Free _ t = ⊤

  or-l : ∀ {a b} → or a b ≡ false → a ≡ false
  or-l {true} ()
  or-l {false} _ = refl

  or-r : ∀ {a b} → or a b ≡ false → b ≡ false
  or-r {true} ()
  or-r {false} q = q

  free-x : ∀ r {x y p s} → Free r (app x y p s) → Free r x
  free-x i0 _ = tt
  free-x i1 _ = tt
  free-x (var m) {x} f = or-l {binds m x} f

  free-y : ∀ r {x y p s} → Free r (app x y p s) → Free r y
  free-y i0 _ = tt
  free-y i1 _ = tt
  free-y (var m) {x} {y} f = or-l {binds m y} (or-r {binds m x} f)

  free-p : ∀ r {x y p s} → Free r (app x y p s) → Free r p
  free-p i0 _ = tt
  free-p i1 _ = tt
  free-p (var m) {x} {y} f = or-r {binds m y} (or-r {binds m x} f)

  free-body : ∀ r {k b} → Free r (plam k b) → Free r b
  free-body i0 _ = tt
  free-body i1 _ = tt
  free-body (var m) {k} f = or-r {k == m} f

  -- The binder of a lambda is not the argument's variable.
  free-binder : ∀ r ρ k q {b} → Free r (plam k b) → pos (upd ρ k q) r ≡ pos ρ r
  free-binder i0 ρ k q _ = refl
  free-binder i1 ρ k q _ = refl
  free-binder (var m) ρ k q f rewrite ==-sym m k | or-l {k == m} f = refl

  pos-isub : ∀ ρ n e r → pos ρ (isub n e r) ≡ pos (upd ρ n (pos ρ e)) r
  pos-isub ρ n e i0 = refl
  pos-isub ρ n e i1 = refl
  pos-isub ρ n e (var m) with m == n
  ... | true = refl
  ... | false = refl

  -- Substitution is an update of the environment.
  sub-val : ∀ n e t ρ → Free e t → val (sub n e t) ρ ≡ val t (upd ρ n (pos ρ e))
  sub-line : ∀ n e t ρ q → Free e t → line (sub n e t) ρ q ≡ line t (upd ρ n (pos ρ e)) q
  sub-val n e (pt v) ρ f = refl
  sub-val n e (pv m) ρ f = refl
  sub-val n e (plam k b) ρ f with k == n in kn
  ... | true rewrite ==-sound k n kn =
    sym (val-ext b (upd-twice ρ n (pos ρ e) inside))
  ... | false =
    trans (sub-val n e b (upd ρ k inside) (free-body e f))
      (trans (cong (λ a → val b (upd (upd ρ k inside) n a)) (free-binder e ρ k inside f))
        (sym (val-ext b (upd-swap ρ n k (pos ρ e) inside kn))))
  sub-val n e (app x y p r) ρ f =
    trans (cong (line (sub n e p) ρ) (pos-isub ρ n e r))
      (sub-line n e p ρ _ (free-p e f))
  sub-line n e (pt v) ρ q f = refl
  sub-line n e (pv m) ρ q f = refl
  sub-line n e (plam k b) ρ q f with k == n in kn
  ... | true rewrite ==-sound k n kn =
    sym (val-ext b (upd-twice ρ n (pos ρ e) q))
  ... | false =
    trans (sub-val n e b (upd ρ k q) (free-body e f))
      (trans (cong (λ a → val b (upd (upd ρ k q) n a)) (free-binder e ρ k q f))
        (sym (val-ext b (upd-swap ρ n k (pos ρ e) q kn))))
  sub-line n e (app x y p r) ρ q f =
    trans (cong (line (sub n e p) ρ) (pos-isub ρ n e r))
      (sub-line n e p ρ _ (free-p e f))

  ----------------------------------------------------------------------
  -- Reduction and well-formedness

  red : Tm → Tm
  red (app x y p i0) = x
  red (app x y p i1) = y
  red (app x y (plam k b) (var m)) = sub k (var m) b
  red t = t

  Ends : Tm → Tm → Tm → Set
  Ends x y p = ∀ ρ → (line p ρ at0 ≡ val x ρ) × (line p ρ at1 ≡ val y ρ)

  WF : Tm → Set
  WF (pt v) = ⊤
  WF (pv n) = ⊤
  WF (plam k b) = WF b
  WF (app x y p r) = WF x × WF y × WF p × Ends x y p × Free r p

  red-sound : ∀ t → WF t → ∀ ρ → val (red t) ρ ≡ val t ρ
  red-sound (pt v) w ρ = refl
  red-sound (pv n) w ρ = refl
  red-sound (plam k b) w ρ = refl
  red-sound (app x y p i0) (_ , _ , _ , ends , _) ρ = sym (_×_.fst (ends ρ))
  red-sound (app x y p i1) (_ , _ , _ , ends , _) ρ = sym (_×_.snd (ends ρ))
  red-sound (app x y (pt v) (var m)) w ρ = refl
  red-sound (app x y (pv n) (var m)) w ρ = refl
  red-sound (app x y (plam k b) (var m)) (_ , _ , _ , _ , f) ρ =
    sub-val k (var m) b ρ (or-r {k == m} f)
  red-sound (app x y (app x′ y′ p r) (var m)) w ρ = refl

  -- An observation can omit any operands that do not contribute to the
  -- selected reduct. Both applications must meet their boundary checks.
  same-reduct : ∀ {t u} → WF t → WF u → red t ≡ red u → ∀ ρ → val t ρ ≡ val u ρ
  same-reduct {t} {u} wt wu eq ρ =
    trans (sym (red-sound t wt ρ))
      (trans (cong (λ r → val r ρ) eq) (red-sound u wu ρ))

  left-demand : ∀ x y p y′ p′ → WF (app x y p i0) → WF (app x y′ p′ i0) →
    ∀ ρ → val (app x y p i0) ρ ≡ val (app x y′ p′ i0) ρ
  left-demand x y p y′ p′ = λ w w′ → same-reduct {app x y p i0} {app x y′ p′ i0} w w′ refl

  right-demand : ∀ x y p x′ p′ → WF (app x y p i1) → WF (app x′ y p′ i1) →
    ∀ ρ → val (app x y p i1) ρ ≡ val (app x′ y p′ i1) ρ
  right-demand x y p x′ p′ = λ w w′ → same-reduct {app x y p i1} {app x′ y p′ i1} w w′ refl

  body-demand : ∀ x y x′ y′ k b m → WF (app x y (plam k b) (var m)) →
    WF (app x′ y′ (plam k b) (var m)) → ∀ ρ →
    val (app x y (plam k b) (var m)) ρ ≡ val (app x′ y′ (plam k b) (var m)) ρ
  body-demand x y x′ y′ k b m w w′ =
    same-reduct {app x y (plam k b) (var m)} {app x′ y′ (plam k b) (var m)} w w′ refl

  -- The opening of a checked path wrapper and a direct opening of its
  -- captured body may choose different fresh names for the same point.
  -- Only the body needs to admit substitution of the second name.
  open-captured : ∀ x y k b m n → WF (app x y (plam k b) (var m)) →
    Free (var n) b → ∀ ρ → ρ m ≡ ρ n →
    val (red (app x y (plam k b) (var m))) ρ ≡ val (sub k (var n) b) ρ
  open-captured x y k b m n w f ρ point =
    trans (red-sound (app x y (plam k b) (var m)) w ρ)
      (trans (cong (line (plam k b) ρ) point) (sym (sub-val k (var n) b ρ f)))

  -- An endpoint.
  data End : Set where
    zero-end one-end : End

  ⌜_⌝ : End → I
  ⌜ zero-end ⌝ = i0
  ⌜ one-end ⌝ = i1

  end-free : ∀ e t → Free ⌜ e ⌝ t
  end-free zero-end t = tt
  end-free one-end t = tt

  binds-sub : ∀ m n e t → binds m (sub n ⌜ e ⌝ t) ≡ binds m t
  binds-sub m n e (pt v) = refl
  binds-sub m n e (pv k) = refl
  binds-sub m n e (plam k b) with k == n
  ... | true = refl
  ... | false = cong (or (k == m)) (binds-sub m n e b)
  binds-sub m n e (app x y p r)
    rewrite binds-sub m n e x | binds-sub m n e y | binds-sub m n e p = refl

  free-sub : ∀ n e r p → Free r p → Free (isub n ⌜ e ⌝ r) (sub n ⌜ e ⌝ p)
  free-sub n e i0 p f = tt
  free-sub n e i1 p f = tt
  free-sub n e (var m) p f with m == n
  ... | true = end-free e (sub n ⌜ e ⌝ p)
  ... | false = trans (binds-sub m n e p) f

  -- Substituting an endpoint keeps a term well formed.
  wf-sub : ∀ n e t → WF t → WF (sub n ⌜ e ⌝ t)
  wf-sub n e (pt v) w = tt
  wf-sub n e (pv m) w = tt
  wf-sub n e (plam k b) w with k == n
  ... | true = w
  ... | false = wf-sub n e b w
  wf-sub n e (app x y p r) (wx , wy , wp , ends , f) =
    wf-sub n e x wx , wf-sub n e y wy , wf-sub n e p wp , ends′ ,
    free-sub n e r p f
    where
    ends′ : Ends (sub n ⌜ e ⌝ x) (sub n ⌜ e ⌝ y) (sub n ⌜ e ⌝ p)
    ends′ ρ =
      trans (sub-line n ⌜ e ⌝ p ρ at0 (end-free e p))
        (trans (_×_.fst (ends (upd ρ n (pos ρ ⌜ e ⌝)))) (sym (sub-val n ⌜ e ⌝ x ρ (end-free e x)))) ,
      trans (sub-line n ⌜ e ⌝ p ρ at1 (end-free e p))
        (trans (_×_.snd (ends (upd ρ n (pos ρ ⌜ e ⌝)))) (sym (sub-val n ⌜ e ⌝ y ρ (end-free e y))))

  -- Reducing commutes with substituting an endpoint, up to denotation.
  commute : ∀ t → WF t → ∀ n e ρ →
            val (red (sub n ⌜ e ⌝ t)) ρ ≡ val (sub n ⌜ e ⌝ (red t)) ρ
  commute t w n e ρ =
    trans (red-sound (sub n ⌜ e ⌝ t) (wf-sub n e t w) ρ)
      (trans (sub-val n ⌜ e ⌝ t ρ (end-free e t))
        (trans (sym (red-sound t w ρ′))
          (sym (sub-val n ⌜ e ⌝ (red t) ρ (end-free e (red t))))))
    where
    ρ′ : Env
    ρ′ = upd ρ n (pos ρ ⌜ e ⌝)

  -- A square boundary checks both ends of each incident edge.
  -- This condition alone does not assert the existence of a filler.
  record Boundary (a₀₀ a₀₁ a₁₀ a₁₁ p q r s : Tm) : Set where
    constructor boundary
    field
      row₀ : Ends a₀₀ a₀₁ p
      row₁ : Ends a₁₀ a₁₁ q
      col₀ : Ends a₀₀ a₁₀ r
      col₁ : Ends a₀₁ a₁₁ s

  flip : ∀ {a b c d p q r s} → Boundary a b c d p q r s → Boundary a c b d r s p q
  flip (boundary top bottom left right) = boundary left right top bottom

  -- One fixed edge already determines its first corner. This also
  -- applies after transposition, when that edge becomes a column.
  first-unique : ∀ a a′ b b′ p → Ends a b p → Ends a′ b′ p →
    ∀ ρ → val a ρ ≡ val a′ ρ
  first-unique a a′ b b′ p left right ρ = trans (sym (_×_.fst (left ρ))) (_×_.fst (right ρ))

-- Without the boundary check the two orders differ: a path from true to
-- false whose lambda body is constantly false, applied to a variable that
-- is then set to i0.
module Unchecked where
  open FaceSystems using (Position; inside; Empty)
  open PathEndpoints Bool (λ _ _ → true) using
    (i0; var; Tm; pt; plam; app; Env; val; sub; red; Ends; module _×_)

  lam-false : Tm
  lam-false = plam 0 (pt false)

  redex : Tm
  redex = app (pt true) (pt false) lam-false (var 1)

  everywhere-inside : Env
  everywhere-inside _ = inside

  substitute-first : val (red (sub 1 i0 redex)) everywhere-inside ≡ true
  substitute-first = refl

  reduce-first : val (sub 1 i0 (red redex)) everywhere-inside ≡ false
  reduce-first = refl

  -- The lambda fails its boundary check, so the term is not well formed.
  unchecked : Ends (pt true) (pt false) lam-false → Empty
  unchecked ends with _×_.fst (ends everywhere-inside)
  ... | ()

-- The open square of decision 0705. A and B are grammars of neutral
-- forms. In particular g stands for the first projection of an unknown
-- section. A line can join two distinct forms without making them the
-- same form. This models endpoint conversion in this fragment only.
module SquareCorner where
  open FaceSystems using (Position; at0; inside; at1; Empty)
  open import Agda.Builtin.Unit using (tt)

  mutual
    data A : Set where
      x ηᵢ : A
      g : B → A
    data B : Set where
      f : A → B
      εᵢ : B

  η : Position → A
  η at0 = g (f x)
  η inside = ηᵢ
  η at1 = x

  -- Path variable zero stands for cong f (η x), variable one for
  -- ε (f x). Both run from f (g (f x)) to f x.
  edges : ℕ → Position → B
  edges zero i = f (η i)
  edges (suc _) at0 = f (g (f x))
  edges (suc _) inside = εᵢ
  edges (suc _) at1 = f x

  open PathEndpoints B edges using
    (trans; i0; var; Tm; pt; pv; plam; app; Env; val; sub; red; Ends; WF; commute; Boundary
    ; boundary; _,_; flip; first-unique; ⌜_⌝)

  start end : Tm
  start = pt (f (g (f x)))
  end = pt (f x)

  -- Expose a beta step by eta-expanding the first edge.
  first : Tm
  first = plam 0 (app start end (pv 0) (var 0))

  first-ends : Ends start end first
  first-ends ρ = refl , refl

  checked : Boundary start end start end first (pv 1) start end
  checked = boundary first-ends (λ ρ → refl , refl)
    (λ ρ → refl , refl) (λ ρ → refl , refl)

  flipped : Boundary start start end end start end first (pv 1)
  flipped = flip checked

  ρ₀ : Env
  ρ₀ _ = inside

  distinct : f (g (f x)) ≡ f x → Empty
  distinct ()

  -- Even if all the other edges and corners can be chosen freely,
  -- the first row cannot start at f x.
  mismatched : ∀ {b c d q r s} → Boundary end b c d first q r s → Empty
  mismatched {b} bad =
    distinct (first-unique start end end b first first-ends (Boundary.row₀ bad) ρ₀)

  application : Tm → Tm
  application corner = app corner end first (var 1)

  -- Supplying f x instead would select that corner by endpoint
  -- reduction, while beta reduction would expose the edge's own start.
  substitute-first : val (red (sub 1 i0 (application end))) ρ₀ ≡ f x
  substitute-first = refl

  reduce-first : val (sub 1 i0 (red (application end))) ρ₀ ≡ f (g (f x))
  reduce-first = refl

  disagree : val (red (sub 1 i0 (application end))) ρ₀ ≡
             val (sub 1 i0 (red (application end))) ρ₀ → Empty
  disagree eq = distinct (trans (sym reduce-first) (trans (sym eq) substitute-first))

  well-formed : WF (application start)
  well-formed = tt , tt , (tt , tt , tt , (λ ρ → refl , refl) , refl) , first-ends , refl

  agree : ∀ e ρ → val (red (sub 1 ⌜ e ⌝ (application start))) ρ ≡
                  val (sub 1 ⌜ e ⌝ (red (application start))) ρ
  agree e ρ = commute (application start) well-formed 1 e ρ

------------------------------------------------------------------------
-- Level maxima compare atoms both ways

-- `level_maximum` merges the atoms of a maximum by `same_atom`, a
-- syntactic comparison of quoted atoms, and `Unify.level_equal` compares
-- them by conversion. This section uses the normal-form model of
-- `unify.agda` (module `LevelOrder`) to state what that mismatch costs.
module LevelAtoms where
  import unify
  open import Agda.Builtin.Nat using (_==_)
  open unify.LevelOrder using
    (Empty; Either; left; right; z≤n; s≤s; max-right; max-least; Atom; atom; Lvl; lvl; Env
    ; sem*; sem; _&&_; elem; all-in; size; &&-left; &&-right; ||-cases; ==-sound; _∈_; here
    ; there; all-below; all-in-below; ≤-max-≡; one-not-≤-zero)
    renaming
    (equal to one-sided; _≤_ to _≤ₗ_; ≤-trans to ≤ₗ-trans; cong-suc to cong-sucₗ)

  -- One-sided inclusion is sound only for normal forms. `one-sided`
  -- (`LevelOrder.equal`) asks that every left atom appear on the right and
  -- that the counts agree, which forces the lists to hold the same atoms
  -- only when the left list has no two atoms that compare equal. The
  -- model's `maximum` keeps that invariant, because it merges atoms by the
  -- same variable comparison that `one-sided` uses. Here `level_maximum`
  -- merges by `same_atom` while `level_equal` compared by conversion, so
  -- `f x` and `f tt` with `x : ⊤` stayed apart in a maximum yet played the
  -- part of two copies of one variable below: `f x ⊔ f tt` was found equal
  -- to `f tt ⊔ c`, which gave `Set : Set`. `level_equal` now checks both
  -- inclusions, as `mutual-equal` does.
  twice-a a-or-b : Lvl
  twice-a = lvl 0 (atom 0 0 ∷ atom 0 0 ∷ [])
  a-or-b = lvl 0 (atom 0 0 ∷ atom 1 0 ∷ [])

  _ : one-sided twice-a a-or-b ≡ true
  _ = refl

  b-is-one : Env
  b-is-one zero = 0
  b-is-one (suc _) = 1

  _ : sem twice-a b-is-one ≡ 0
  _ = refl

  _ : sem a-or-b b-is-one ≡ 1
  _ = refl

  -- So `one-sided` alone does not give equal values on every list.
  one-sided-unsound :
    (∀ a b → one-sided a b ≡ true → ∀ ρ → sem b ρ ≤ₗ sem a ρ) → Empty
  one-sided-unsound f = one-not-≤-zero (f twice-a a-or-b refl b-is-one)

  -- Inclusion both ways needs no invariant: it is sound for any lists,
  -- whatever comparison found the atoms, as long as that comparison
  -- implies equal values.
  mutual-equal : Lvl → Lvl → Bool
  mutual-equal (lvl c as) (lvl d bs) = (c == d) && all-in as bs && all-in bs as

  ≤-both : ∀ {m n} → m ≤ₗ n → n ≤ₗ m → m ≡ n
  ≤-both z≤n z≤n = refl
  ≤-both (s≤s p) (s≤s q) = cong-sucₗ (≤-both p q)

  included : ∀ c d as bs ρ → c ≡ d → all-in as bs ≡ true →
    sem (lvl c as) ρ ≤ₗ sem (lvl d bs) ρ
  included c d as bs ρ constants incl =
    max-least (≤-max-≡ (sem* bs ρ) constants)
      (≤ₗ-trans (all-below ρ as bs (all-in-below as bs incl))
        (max-right d (sem* bs ρ)))

  ≡-sym : ∀ {m n : ℕ} → m ≡ n → n ≡ m
  ≡-sym refl = refl

  mutual-equal-sound : ∀ a b → mutual-equal a b ≡ true →
    ∀ ρ → sem a ρ ≡ sem b ρ
  mutual-equal-sound (lvl c as) (lvl d bs) p ρ =
    ≤-both
      (included c d as bs ρ constants (&&-left incl))
      (included d c bs as ρ (≡-sym constants) (&&-right {all-in as bs} incl))
    where
      constants = ==-sound c d (&&-left p)
      incl = &&-right {c == d} p

  -- It refuses the pair that `equal` accepted.
  _ : mutual-equal twice-a a-or-b ≡ false
  _ = refl

  -- Pigeonhole: one-sided inclusion with equal counts is sound when the
  -- left list holds no atom twice under the comparison `one-sided` uses.
  -- Every left atom is on the right and the counts agree, so a right atom
  -- missing on the left would leave the left atoms inside one fewer
  -- places. That is the invariant `level_maximum` must keep for a
  -- one-sided `level_equal` to be sound; with `same_atom` coarser than
  -- conversion it did not, and `level_equal` checks both inclusions.
  open unify.LevelCompleteness using (not-suc-≤; absurd) renaming (≤-≡ to ≤ₗ-≡)
  open unify.LevelNormalCompleteness using
    (Distinct; none; cons; drop; drop-size; drop-keeps;
     elem-complete; all-in-complete)

  data Apart : List Atom → Set where
    nil : Apart []
    _∷_ : ∀ {a as} → (a ∈ as → Empty) → Apart as → Apart (a ∷ as)

  -- Normal forms keep variables apart, which keeps atoms apart.
  distinct-apart : ∀ {as} → Distinct as → Apart as
  distinct-apart none = nil
  distinct-apart (cons f d) = f ∷ distinct-apart d

  -- `elem` and `all-in` find exactly the members.
  same-head : ∀ {x y k j bs} → x ≡ y → k ≡ j → atom x k ∈ (atom y j ∷ bs)
  same-head refl refl = here

  elem-member : ∀ a bs → elem a bs ≡ true → a ∈ bs
  elem-member a [] ()
  elem-member (atom x k) (atom y j ∷ bs) p with ||-cases {(x == y) && (k == j)} p
  ... | left q = same-head (==-sound x y (&&-left q)) (==-sound k j (&&-right {x == y} q))
  ... | right q = there (elem-member (atom x k) bs q)

  all-in-member : ∀ as bs → all-in as bs ≡ true → ∀ {a} → a ∈ as → a ∈ bs
  all-in-member (a ∷ as) bs p here = elem-member a bs (&&-left p)
  all-in-member (b ∷ as) bs p (there m) = all-in-member as bs (&&-right {elem b bs} p) m

  true-false : true ≡ false → Empty
  true-false ()

  decide : ∀ a bs → Either (a ∈ bs) (a ∈ bs → Empty)
  decide a bs = go (elem a bs) refl
    where
      go : ∀ e → elem a bs ≡ e → Either (a ∈ bs) (a ∈ bs → Empty)
      go true p = left (elem-member a bs p)
      go false p = right (λ m → true-false (unify.trans (sym (elem-complete m)) p))

  -- An apart list inside another is no longer than it.
  apart-size : ∀ {L M} → Apart L → (∀ {a} → a ∈ L → a ∈ M) → size L ≤ₗ size M
  apart-size {[]} _ _ = z≤n
  apart-size {a ∷ L} (f ∷ d) sub =
    ≤ₗ-≡ refl (sym (drop-size (sub here))) (s≤s (apart-size d inner))
    where
      inner : ∀ {b} → b ∈ L → b ∈ drop (sub here)
      inner m with drop-keeps (sub here) (sub (there m))
      ... | left refl = absurd (f m)
      ... | right n = n

  pigeonhole : ∀ {as bs} → Apart as → (∀ {a} → a ∈ as → a ∈ bs) →
    size as ≡ size bs → ∀ {b} → b ∈ bs → b ∈ as
  pigeonhole {as} d sub counts {b} m with decide b as
  ... | left n = n
  ... | right out =
    absurd (not-suc-≤ _ (≤ₗ-≡ (unify.trans counts (drop-size m)) refl (apart-size d inner)))
    where
      inner : ∀ {a} → a ∈ as → a ∈ drop m
      inner n with drop-keeps m (sub n)
      ... | left refl = absurd (out n)
      ... | right k = k

  one-sided-sound : ∀ a b → Apart (Lvl.atoms a) → one-sided a b ≡ true →
    ∀ ρ → sem a ρ ≡ sem b ρ
  one-sided-sound (lvl c as) (lvl d bs) apart p ρ =
    ≤-both
      (included c d as bs ρ constants incl)
      (included d c bs as ρ (≡-sym constants)
        (all-in-complete bs (pigeonhole apart (all-in-member as bs incl) counts)))
    where
      constants = ==-sound c d (&&-left p)
      rest = &&-right {c == d} p
      counts = ==-sound (size as) (size bs) (&&-left rest)
      incl = &&-right {size as == size bs} rest

  -- A normal left side is enough.
  normal-sound : ∀ a b → Distinct (Lvl.atoms a) → one-sided a b ≡ true →
    ∀ ρ → sem a ρ ≡ sem b ρ
  normal-sound a b d = one-sided-sound a b (distinct-apart d)

  -- The invariant is needed on the left: the right side of the bad pair is
  -- apart, and its left side is not.
  a-not-after-b : atom 0 0 ∈ (atom 1 0 ∷ []) → Empty
  a-not-after-b (there ())

  b-alone : atom 1 0 ∈ [] → Empty
  b-alone ()

  right-apart : Apart (Lvl.atoms a-or-b)
  right-apart = a-not-after-b ∷ (b-alone ∷ nil)

  left-twice : Apart (Lvl.atoms twice-a) → Empty
  left-twice (f ∷ _) = f here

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

-- Each live slot carries an exclusive upper bound for its free levels.
-- A skipped slot cannot be used to construct a Live witness. This assumes
-- the syntax analysis marks every read, including under binders.
module TransportScope where
  larger : ℕ → ℕ → ℕ
  larger zero n = n
  larger (suc m) zero = suc m
  larger (suc m) (suc n) = suc (larger m n)

  first : ∀ m n → m ≤ larger m n
  first zero _ = z≤n
  first (suc m) zero = ≤-refl (suc m)
  first (suc m) (suc n) = s≤s (first m n)

  second : ∀ m n → n ≤ larger m n
  second zero n = ≤-refl n
  second (suc m) zero = z≤n
  second (suc m) (suc n) = s≤s (second m n)

  bound : List (Maybe ℕ) → ℕ
  bound [] = zero
  bound (nothing ∷ xs) = bound xs
  bound (just n ∷ xs) = larger n (bound xs)

  data Live (i : ℕ) : List (Maybe ℕ) → Set where
    read : ∀ {n xs} → suc i ≤ n → Live i (just n ∷ xs)
    next : ∀ {x xs} → Live i xs → Live i (x ∷ xs)

  fresh : ∀ {i xs} → Live i xs → suc i ≤ bound xs
  fresh (read {n} {xs} p) = ≤-trans p (first n (bound xs))
  fresh (next {nothing} p) = fresh p
  fresh (next {just n} {xs} p) = ≤-trans (fresh p) (second n (bound xs))

  -- A completed subtree stores its own bound, independent of the bound
  -- accumulated while inspecting siblings in a previous traversal.
  merge-fresh : ∀ previous {i xs saved} → Live i xs → saved ≡ bound xs →
    suc i ≤ larger previous saved
  merge-fresh previous {xs = xs} live refl =
    ≤-trans (fresh live) (second previous (bound xs))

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

-- Agda's trX clause for a cast has an inner move in the starting
-- fiber, an identity branch at refl and an outer move along the
-- corrected index. A direct field with identity transport can
-- discard both moves independently of the corrected line.
module IdentityCastProjection {a r b : Level}
  (A : Set a) (R : A → Set r) (B : Set b)
  (project : ∀ x → R x → B)
  (move : (q : FaceSystems.Position → A) →
    R (q FaceSystems.at0) → R (q FaceSystems.at1))
  (moveField : B → B)
  (direct : ∀ q u → project (q FaceSystems.at1) (move q u) ≡
    moveField (project (q FaceSystems.at0) u)) where
  open FaceSystems using (Position; at0; at1)

  cast : (q : Position → A) → R (q at0) → R (q at1)
  cast q u = move q (move (λ _ → q at0) u)

  twice : ∀ q u → project (q at1) (cast q u) ≡
    moveField (moveField (project (q at0) u))
  twice q u
    rewrite direct q (move (λ _ → q at0) u)
          | direct (λ _ → q at0) u = refl

  fixed : (∀ x → moveField x ≡ x) →
    ∀ q u → project (q at1) (cast q u) ≡ project (q at0) u
  fixed ident q u
    rewrite twice q u
          | ident (moveField (project (q at0) u))
          | ident (project (q at0) u) = refl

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

----------------------------------------------------------------------
-- primFaceForall: `∀ i. φ` over faces in disjunctive normal form, as
-- Agda 2.8.0's primFaceForall' computes it (Primitive/Cubical.hs): keep
-- the conjunctions that do not mention i. A face is a list of
-- conjunctions of the literals `i = 0` and `i = 1`, over the vertex model
-- of `FaceSystems`, where i is at 0, at 1, or strictly inside. Proves:
--
-- * `forall-free`, `forall-independent`: `∀ i. φ` does not mention i, so
--   moving i does not change whether it holds.
-- * `forall-sound`: where `∀ i. φ` holds, φ holds at every position of i,
--   and so at both endpoints.
-- * `forall-keeps`: every conjunction of φ that does not mention i is a
--   conjunction of `∀ i. φ`.
-- * `forall-complete`: where φ holds with i strictly inside, `∀ i. φ`
--   holds. With `forall-sound`, `∀ i. φ` holds exactly where φ holds at
--   every position of i.
-- * `ends-not-forall`: `(i = 0) ∨ (i = 1)` holds at both endpoints of i
--   while `∀ i` of it is the empty face, so holding at both endpoints is
--   weaker than `∀ i. φ`.
--
-- A specification proof about the rule, not about eval.ml.
module FaceForall where
  open FaceSystems using (Position; at0; at1; inside; Point; is0; is1; and; or)
  open FaceClauses using (Lit; lo; hi; sat; trans)
  open import Agda.Builtin.Nat using (_==_)

  Faces : Set
  Faces = List (List Lit)

  holds : Point → Faces → Bool
  holds p [] = false
  holds p (c ∷ cs) = or (sat p c) (holds p cs)

  var : Lit → ℕ
  var (lo i) = i
  var (hi i) = i

  mentions : ℕ → List Lit → Bool
  mentions i [] = false
  mentions i (l ∷ ls) = or (var l == i) (mentions i ls)

  not : Bool → Bool
  not true = false
  not false = true

  keep : Bool → List Lit → Faces → Faces
  keep true c cs = c ∷ cs
  keep false _ cs = cs

  face-forall : ℕ → Faces → Faces
  face-forall i [] = []
  face-forall i (c ∷ cs) = keep (not (mentions i c)) c (face-forall i cs)

  -- The point p with i moved to q.
  choose : Bool → Position → Position → Position
  choose true q _ = q
  choose false _ r = r

  set : Point → ℕ → Position → Point
  set p i q j = choose (j == i) q (p j)

  -- Boolean lemmas.
  or-false-left : ∀ a b → or a b ≡ false → a ≡ false
  or-false-left false b _ = refl
  or-false-left true b ()

  or-false-right : ∀ a b → or a b ≡ false → b ≡ false
  or-false-right false b e = e
  or-false-right true b ()

  or-false : ∀ {a b} → a ≡ false → b ≡ false → or a b ≡ false
  or-false refl refl = refl

  or-left : ∀ {a} b → a ≡ true → or a b ≡ true
  or-left b refl = refl

  or-right : ∀ a {b} → b ≡ true → or a b ≡ true
  or-right true _ = refl
  or-right false e = e

  or-cases : ∀ a b {R : Set} → or a b ≡ true → (a ≡ true → R) → (b ≡ true → R) → R
  or-cases true b _ left _ = left refl
  or-cases false b e _ right = right e

  cong₂ : {A B C : Set} (f : A → B → C) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  cong₂ f refl refl = refl

  -- A literal on another variable does not see i move.
  choose-other : ∀ (f : Position → Bool) b q r → b ≡ false → f (choose b q r) ≡ f r
  choose-other f false q r _ = refl
  choose-other f true q r ()

  lit-other : ∀ p i q l → (var l == i) ≡ false →
    sat (set p i q) (l ∷ []) ≡ sat p (l ∷ [])
  lit-other p i q (lo j) e =
    cong₂ and (choose-other is0 (j == i) q (p j) e) refl
  lit-other p i q (hi j) e =
    cong₂ and (choose-other is1 (j == i) q (p j) e) refl

  -- `sat p (l ∷ ls)` is `and` of the literal and the rest.
  sat-cons : ∀ p l ls → sat p (l ∷ ls) ≡ and (sat p (l ∷ [])) (sat p ls)
  sat-cons p (lo j) ls with is0 (p j)
  ... | true = refl
  ... | false = refl
  sat-cons p (hi j) ls with is1 (p j)
  ... | true = refl
  ... | false = refl

  sat-free : ∀ p i q c → mentions i c ≡ false → sat (set p i q) c ≡ sat p c
  sat-free p i q [] _ = refl
  sat-free p i q (l ∷ ls) e =
    trans (sat-cons (set p i q) l ls)
      (trans
        (cong₂ and
          (lit-other p i q l (or-false-left (var l == i) (mentions i ls) e))
          (sat-free p i q ls (or-false-right (var l == i) (mentions i ls) e)))
        (sym (sat-cons p l ls)))

  data Each (P : List Lit → Set) : Faces → Set where
    [] : Each P []
    _∷_ : ∀ {c cs} → P c → Each P cs → Each P (c ∷ cs)

  Free : ℕ → List Lit → Set
  Free i c = mentions i c ≡ false

  free-step : ∀ i c cs (m : Bool) → mentions i c ≡ m → Each (Free i) cs →
    Each (Free i) (keep (not m) c cs)
  free-step i c cs true _ rest = rest
  free-step i c cs false e rest = e ∷ rest

  forall-free : ∀ i φ → Each (Free i) (face-forall i φ)
  forall-free i [] = []
  forall-free i (c ∷ cs) = free-step i c (face-forall i cs) (mentions i c) refl (forall-free i cs)

  free-holds : ∀ p i q cs → Each (Free i) cs → holds (set p i q) cs ≡ holds p cs
  free-holds p i q [] [] = refl
  free-holds p i q (c ∷ cs) (e ∷ rest) =
    cong₂ or (sat-free p i q c e) (free-holds p i q cs rest)

  forall-independent : ∀ p i q φ → holds (set p i q) (face-forall i φ) ≡ holds p (face-forall i φ)
  forall-independent p i q φ = free-holds p i q (face-forall i φ) (forall-free i φ)

  -- Soundness.
  sound-step : ∀ p i q c cs (m : Bool) → mentions i c ≡ m →
    (holds p (face-forall i cs) ≡ true → holds (set p i q) cs ≡ true) →
    holds p (keep (not m) c (face-forall i cs)) ≡ true → holds (set p i q) (c ∷ cs) ≡ true
  sound-step p i q c cs true _ rest h = or-right (sat (set p i q) c) (rest h)
  sound-step p i q c cs false e rest h =
    or-cases (sat p c) (holds p (face-forall i cs)) h
      (λ s → or-left (holds (set p i q) cs) (trans (sat-free p i q c e) s))
      (λ r → or-right (sat (set p i q) c) (rest r))

  forall-sound : ∀ p i q φ → holds p (face-forall i φ) ≡ true → holds (set p i q) φ ≡ true
  forall-sound p i q [] ()
  forall-sound p i q (c ∷ cs) h =
    sound-step p i q c cs (mentions i c) refl (forall-sound p i q cs) h

  infixr 4 _,_
  record _×_ (A B : Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B

  forall-ends : ∀ p i φ → holds p (face-forall i φ) ≡ true →
    (holds (set p i at0) φ ≡ true) × (holds (set p i at1) φ ≡ true)
  forall-ends p i φ h = forall-sound p i at0 φ h , forall-sound p i at1 φ h

  -- Every conjunction that does not mention i is kept.
  data _∈_ (c : List Lit) : Faces → Set where
    here : ∀ {cs} → c ∈ (c ∷ cs)
    there : ∀ {d cs} → c ∈ cs → c ∈ (d ∷ cs)

  keep-here : ∀ c cs (m : Bool) → m ≡ false → c ∈ keep (not m) c cs
  keep-here c cs false _ = here
  keep-here c cs true ()

  keep-there : ∀ {c} d cs (b : Bool) → c ∈ cs → c ∈ keep b d cs
  keep-there d cs true m = there m
  keep-there d cs false m = m

  forall-keeps : ∀ i c φ → c ∈ φ → mentions i c ≡ false → c ∈ face-forall i φ
  forall-keeps i c (c ∷ cs) here e = keep-here c (face-forall i cs) (mentions i c) e
  forall-keeps i c (d ∷ cs) (there m) e =
    keep-there d (face-forall i cs) (not (mentions i d)) (forall-keeps i c cs m e)

  -- Completeness: a conjunction that holds with i strictly inside does
  -- not mention i.

  inside-other : ∀ p i l → sat (set p i inside) (l ∷ []) ≡ true → (var l == i) ≡ false
  inside-other p i (lo j) e with j == i | e
  ... | false | _ = refl
  ... | true | ()
  inside-other p i (hi j) e with j == i | e
  ... | false | _ = refl
  ... | true | ()

  and-left : ∀ a b → and a b ≡ true → a ≡ true
  and-left true b _ = refl
  and-left false b ()

  and-right : ∀ a b → and a b ≡ true → b ≡ true
  and-right true b e = e
  and-right false b ()

  inside-free : ∀ p i c → sat (set p i inside) c ≡ true → mentions i c ≡ false
  inside-free p i [] _ = refl
  inside-free p i (l ∷ ls) e =
    let e′ = trans (sym (sat-cons (set p i inside) l ls)) e in
    or-false
      (inside-other p i l (and-left (sat (set p i inside) (l ∷ [])) (sat (set p i inside) ls) e′))
      (inside-free p i ls (and-right (sat (set p i inside) (l ∷ [])) (sat (set p i inside) ls) e′))

  keep-holds : ∀ p c cs (m : Bool) → m ≡ false → sat p c ≡ true → holds p (keep (not m) c cs) ≡ true
  keep-holds p c cs false _ s = or-left (holds p cs) s
  keep-holds p c cs true () s

  keep-rest : ∀ p c cs (b : Bool) → holds p cs ≡ true → holds p (keep b c cs) ≡ true
  keep-rest p c cs true h = or-right (sat p c) h
  keep-rest p c cs false h = h

  forall-complete : ∀ p i φ → holds (set p i inside) φ ≡ true → holds p (face-forall i φ) ≡ true
  forall-complete p i [] ()
  forall-complete p i (c ∷ cs) h =
    or-cases (sat (set p i inside) c) (holds (set p i inside) cs) h
      (λ s →
        let free = inside-free p i c s in
        keep-holds p c (face-forall i cs) (mentions i c) free
          (trans (sym (sat-free p i inside c free)) s))
      (λ r → keep-rest p c (face-forall i cs) (not (mentions i c)) (forall-complete p i cs r))

  -- `(i = 0) ∨ (i = 1)` holds at both endpoints of i, but not inside, and
  -- `∀ i` of it is empty.
  ends : Faces
  ends = (lo 0 ∷ []) ∷ (hi 0 ∷ []) ∷ []

  ends-forall : face-forall 0 ends ≡ []
  ends-forall = refl

  ends-at-ends : ∀ p → (holds (set p 0 at0) ends ≡ true) × (holds (set p 0 at1) ends ≡ true)
  ends-at-ends p = refl , refl

  ends-not-inside : ∀ p → holds (set p 0 inside) ends ≡ false
  ends-not-inside p = refl

  ends-not-forall : ∀ p → holds p (face-forall 0 ends) ≡ false
  ends-not-forall p = refl

----------------------------------------------------------------------
-- hcomp at Glue: Agda 2.8.0's doGlueKanOp (Primitive/Cubical/Glue.hs)
-- computes
--
--   unglue (hcomp {Glue A T e} {ψ} u u0) =
--     hcomp {A} {ψ ∨ φ}
--       (λ i → [ ψ ↦ λ o → unglue (u i o)
--              ; φ ↦ λ o → equivFun (e o) (hfill (T o) ψ u u0 i) ])
--       (unglue u0)
--
-- where hfill ψ u u0 i = hcomp {ψ ∨ ~ i} (λ j → [ψ ↦ u (i ∧ j); ~ i ↦ u0]) u0.
-- That hcomp in A is well formed only if its system agrees with its base
-- `unglue u0` at i0, and its two branches agree where both faces hold.
-- Over the vertex model (an interval value is an endpoint, a face is a
-- Boolean, and `T φ` is its evidence), for any hcomp in T that reduces
-- to its system at i1 where its face holds, proves:
--
-- * `hfill-i0`, `hfill-face`: hfill is u0 at i0, and is u where ψ holds.
-- * `psi-base`, `phi-base`: at i0, the ψ branch and the φ branch are each
--   `unglue u0`, given the input condition `u i0 = u0` on ψ.
-- * `system-base`: the system at i0 is `unglue u0` on ψ ∨ φ.
-- * `system-coherent`: the two branches agree on ψ ∧ φ at every i.
-- * `vertex`: an hcomp with the face rule exists, so the hypotheses can
--   be met.
--
-- A specification proof about the rule, not about eval.ml.
module GlueComposition where
  open FaceSystems using (T; pick; pick-left; pick-cases; or; and)
  open FaceClauses using (trans)
  open import Agda.Builtin.Unit using (⊤; tt)

  cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

  ~_ : Bool → Bool
  ~ true = false
  ~ false = true

  -- A homogeneous composition in X that, where its face holds, is its
  -- system at i1.
  record Kan (X : Set) : Set where
    field
      hcomp : (φ : Bool) → (Bool → T φ → X) → X → X
      face : ∀ φ u u0 (o : T φ) → hcomp φ u u0 ≡ u true o

  open Kan using (hcomp; face)

  hfill : {X : Set} → Kan X → (ψ : Bool) → (Bool → T ψ → X) → X → Bool → X
  hfill K ψ u u0 i =
    hcomp K (or ψ (~ i)) (λ j → pick ψ (~ i) (u (and i j)) (λ _ → u0)) u0

  hfill-i0 : ∀ {X : Set} (K : Kan X) ψ (u : Bool → T ψ → X) u0 →
    (∀ o → u false o ≡ u0) → hfill K ψ u u0 false ≡ u0
  hfill-i0 K true u u0 start =
    trans (face K true (λ j → pick true true (u (and false j)) (λ _ → u0)) u0 tt) (start tt)
  hfill-i0 K false u u0 _ =
    face K true (λ j → pick false true (u (and false j)) (λ _ → u0)) u0 tt

  hfill-face : ∀ {X : Set} (K : Kan X) (u : Bool → T true → X) u0 i →
    hfill K true u u0 i ≡ u i tt
  hfill-face K u u0 true = face K true (λ j → pick true false (u (and true j)) (λ _ → u0)) u0 tt
  hfill-face K u u0 false = face K true (λ j → pick true true (u (and false j)) (λ _ → u0)) u0 tt

  -- An element of `Glue A [φ ↦ (F , e)]` at a vertex: where φ holds, an
  -- element of F over its image in A.
  record Glued (A F : Set) (φ : Bool) (e : F → A) : Set where
    field
      fiber : T φ → F
      base : A
      coherent : ∀ o → e (fiber o) ≡ base

  open Glued using (fiber; base; coherent)

  module _ {A F : Set} (φ : Bool) (e : F → A) (KF : Kan F)
    (ψ : Bool) (u : Bool → T ψ → Glued A F φ e) (u0 : Glued A F φ e) where

    psi-branch : Bool → T ψ → A
    psi-branch i o = base (u i o)

    phi-branch : Bool → T φ → A
    phi-branch i o = e (hfill KF ψ (λ j o′ → fiber (u j o′) o) (fiber u0 o) i)

    system : Bool → T (or ψ φ) → A
    system i = pick ψ φ (psi-branch i) (phi-branch i)

    module _ (start : ∀ o → u false o ≡ u0) where
      psi-base : ∀ o → psi-branch false o ≡ base u0
      psi-base o = cong base (start o)

      phi-base : ∀ o → phi-branch false o ≡ base u0
      phi-base o =
        trans
          (cong e (hfill-i0 KF ψ (λ j o′ → fiber (u j o′) o) (fiber u0 o)
            (λ o′ → cong (λ g → fiber g o) (start o′))))
          (coherent u0 o)

      system-base : ∀ y → system false y ≡ base u0
      system-base y = pick-cases ψ φ (psi-branch false) (phi-branch false) y psi-base phi-base

    system-coherent : ∀ i (o : T ψ) (o′ : T φ) → psi-branch i o ≡ phi-branch i o′
    system-coherent i o o′ = go ψ u o
      where
        sym′ : {X : Set} {x y : X} → x ≡ y → y ≡ x
        sym′ refl = refl

        go : (ψ′ : Bool) (v : Bool → T ψ′ → Glued A F φ e) (o : T ψ′) →
          base (v i o) ≡ e (hfill KF ψ′ (λ j o″ → fiber (v j o″) o′) (fiber u0 o′) i)
        go true v tt =
          trans (sym′ (coherent (v i tt) o′))
            (cong e (sym′ (hfill-face KF (λ j o″ → fiber (v j o″) o′) (fiber u0 o′) i)))
        go false v ()

  -- The hypotheses can be met: at a vertex, an hcomp whose face does not
  -- hold may return its base.
  vertex : (X : Set) → Kan X
  vertex X = record { hcomp = h ; face = rule }
    where
      h : (φ : Bool) → (Bool → T φ → X) → X → X
      h true u _ = u true tt
      h false _ u0 = u0

      rule : ∀ φ u u0 (o : T φ) → h φ u u0 ≡ u true o
      rule true u u0 tt = refl
      rule false u u0 ()

-- Each publication is a completed read under a fixed evaluator state.
-- The hash and the order of replacement may choose a candidate but
-- cannot establish equality of its value or binder level.
module CompletedReadback {V T : Set} (read : ℕ → V → T) where
  data Lookup (n : ℕ) (v : V) : Set where
    miss : Lookup n v
    found : ∀ {m w} (term : T) → read m w ≡ term → m ≡ n → w ≡ v →
      Lookup n v

  result : ∀ {n v} → Lookup n v → T
  result {n} {v} miss = read n v
  result (found term _ _ _) = term

  correct : ∀ {n v} (entry : Lookup n v) → result entry ≡ read n v
  correct miss = refl
  correct (found _ refl refl refl) = refl

  binder-read : ∀ (lam : T → T) {n v} (entry : Lookup (suc n) v) →
    lam (result entry) ≡ lam (read (suc n) v)
  binder-read lam entry rewrite correct entry = refl

-- A branch can replace the constructor while transforming evidence
-- indexed by that constructor. The observer reads only the final tag.
module ConstructorObservation (Tag : Set) (Field : Tag → Set) where
  data Value : Set where
    pack : (t : Tag) → Field t → Value

  data Tree : Set where
    leaf : (t : Tag) → Field t → Tree
    decide : Bool → Tree → Tree → Tree
    relay : (f : Tag → Tag) → ((t : Tag) → Field t → Field (f t)) → Tree → Tree

  wrap : (f : Tag → Tag) → ((t : Tag) → Field t → Field (f t)) → Value → Value
  wrap f g (pack t x) = pack (f t) (g t x)

  full : Tree → Value
  full (leaf t x) = pack t x
  full (decide true l r) = full l
  full (decide false l r) = full r
  full (relay f g sub) = wrap f g (full sub)

  observe : Tree → Tag
  observe (leaf t _) = t
  observe (decide true l r) = observe l
  observe (decide false l r) = observe r
  observe (relay f _ sub) = f (observe sub)

  tag : Value → Tag
  tag (pack t _) = t

  mapped : ∀ f g v → tag (wrap f g v) ≡ f (tag v)
  mapped f g (pack t x) = refl

  agrees : ∀ tree → tag (full tree) ≡ observe tree
  agrees (leaf t x) = refl
  agrees (decide true l r) = agrees l
  agrees (decide false l r) = agrees r
  agrees (relay f g sub) rewrite mapped f g (full sub) | agrees sub = refl

module ConstructorReadback where
  -- A nullary constructor can take another rewrite step without arguments.
  -- Exhausting the bound has a separate result from reaching a normal form.
  read-back : (ℕ → Maybe ℕ) → ℕ → ℕ → Maybe ℕ
  read-back rules fuel constructor-id with rules constructor-id
  ... | nothing = just constructor-id
  ... | just target with fuel
  ...   | zero = nothing
  ...   | suc remaining = read-back rules remaining target

  leaf : ∀ rules fuel constructor-id → rules constructor-id ≡ nothing →
    read-back rules fuel constructor-id ≡ just constructor-id
  leaf rules fuel constructor-id miss rewrite miss = refl

  cycle : ∀ rules fuel constructor-id → rules constructor-id ≡ just constructor-id →
    read-back rules fuel constructor-id ≡ nothing
  cycle rules zero constructor-id self rewrite self = refl
  cycle rules (suc remaining) constructor-id self rewrite self =
    cycle rules remaining constructor-id self

-- After checking the current tree and constructor, a Boolean family exposes
-- two global leaves. The proposal can be any global number. A mismatch
-- takes the ordinary branch, which charges the same single body step.
module FamilyEntry (Result : Set) (read-global : ℕ → ℕ → Result) where
  leaf : ℕ → ℕ → Bool → ℕ
  leaf low high false = low
  leaf low high true = high

  body : ℕ → ℕ → Maybe Result
  body target zero = nothing
  body target (suc fuel) = just (read-global target fuel)

  checked : ℕ → ℕ → ℕ → Maybe Result
  checked target candidate fuel with compare candidate target
  ... | less _ = body target fuel
  ... | equal _ = body candidate fuel
  ... | greater _ = body target fuel

  agrees : ∀ target candidate fuel →
    checked target candidate fuel ≡ body target fuel
  agrees target candidate fuel with compare candidate target
  ... | less _ = refl
  ... | equal refl = refl
  ... | greater _ = refl

  ordinary : ℕ → ℕ → Bool → ℕ → Maybe Result
  ordinary low high false fuel = body low fuel
  ordinary low high true fuel = body high fuel

  dispatch : ∀ low high tag candidate fuel →
    checked (leaf low high tag) candidate fuel ≡ ordinary low high tag fuel
  dispatch low high false candidate fuel = agrees low candidate fuel
  dispatch low high true candidate fuel = agrees high candidate fuel

-- Specializing a constructor split to a local result. A symbolic environment
-- keeps the origins of its slots. Reading an origin gives the same value as
-- first materializing the whole environment and reading the corresponding slot.
module CaseProjection {V Origin : Set} (read : Origin → V) where
  open import Agda.Builtin.List using (List; []; _∷_)

  data Slot {A : Set} : List A → Set where
    here : ∀ {x xs} → Slot (x ∷ xs)
    there : ∀ {x xs} → Slot xs → Slot (x ∷ xs)

  get : ∀ {A xs} → Slot {A} xs → A
  get (here {x}) = x
  get (there i) = get i

  materialize : List Origin → List V
  materialize [] = []
  materialize (x ∷ xs) = read x ∷ materialize xs

  slot : ∀ {xs} → Slot xs → Slot (materialize xs)
  slot here = here
  slot (there i) = there (slot i)

  projection : ∀ {xs} (i : Slot xs) → get (slot i) ≡ read (get i)
  projection here = refl
  projection (there i) = projection i

  -- A Bound (Var i) introduces another reference to the very same origin.
  alias : ∀ {xs} (i : Slot xs) → get (here {x = read (get i)} {materialize xs}) ≡ get (slot i)
  alias here = refl
  alias (there i) = alias i

------------------------------------------------------------------------
-- Erasing equality evidence

-- The evaluator compares normal endpoint syntax. This model starts with
-- the equality evidence of a successful comparison and proves the two
-- outcomes using ordinary equality elimination.
module EraseEquality where
  data Comparison {a} {A : Set a} (x y : A) : Set a where
    equal : x ≡ y → Comparison x y
    stuck : Comparison x y

  erase : ∀ {a} {A : Set a} {x y : A} →
    Comparison x y → (proof : x ≡ y) → x ≡ y
  erase (equal refl) _ = refl
  erase stuck proof = proof

  same-endpoints : ∀ {a} {A : Set a} {x : A} (proof : x ≡ x) →
    erase (equal refl) proof ≡ refl
  same-endpoints proof = refl

  waits-for-endpoints : ∀ {a} {A : Set a} {x y : A} (proof : x ≡ y) →
    erase stuck proof ≡ proof
  waits-for-endpoints proof = refl

------------------------------------------------------------------------
-- Demanded operands

-- A call to a function whose clause may discard an argument evaluates an
-- operand only when the selected leaf reads its cell. Every other cell
-- holds a fixed value. In this model a term can read a cell, combine two
-- results, or bind a result for its body. If two environments agree on
-- each cell that the term reads, evaluation gives the same result. Replacing
-- the cells outside a read mask therefore preserves the value.
module DemandedOperands (V : Set) (unread : V) (combine : V → V → V) where
  data Term : Set where
    var : ℕ → Term
    lit : V → Term
    node : Term → Term → Term
    bind : Term → Term → Term

  lookup : List V → ℕ → V
  lookup [] _ = unread
  lookup (x ∷ _) zero = x
  lookup (_ ∷ xs) (suc n) = lookup xs n

  evaluate : List V → Term → V
  evaluate ρ (var n) = lookup ρ n
  evaluate ρ (lit v) = v
  evaluate ρ (node s t) = combine (evaluate ρ s) (evaluate ρ t)
  evaluate ρ (bind s t) = evaluate (evaluate ρ s ∷ ρ) t

  -- The cells a term reads, by de Bruijn index. A body under a binder
  -- reads index n of the enclosing environment as index suc n.
  data Reads : Term → ℕ → Set where
    here : ∀ {n} → Reads (var n) n
    left : ∀ {s t n} → Reads s n → Reads (node s t) n
    right : ∀ {s t n} → Reads t n → Reads (node s t) n
    bound : ∀ {s t n} → Reads s n → Reads (bind s t) n
    under : ∀ {s t n} → Reads t (suc n) → Reads (bind s t) n

  combine-both : ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → combine a b ≡ combine a′ b′
  combine-both refl refl = refl

  demanded : ∀ ρ σ t → (∀ n → Reads t n → lookup ρ n ≡ lookup σ n) →
    evaluate ρ t ≡ evaluate σ t
  demanded ρ σ (var n) agree = agree n here
  demanded ρ σ (lit v) agree = refl
  demanded ρ σ (node s t) agree =
    combine-both (demanded ρ σ s (λ n r → agree n (left r)))
      (demanded ρ σ t (λ n r → agree n (right r)))
  demanded ρ σ (bind s t) agree =
    demanded (evaluate ρ s ∷ ρ) (evaluate σ s ∷ σ) t extended
    where
      extended : ∀ n → Reads t n →
        lookup (evaluate ρ s ∷ ρ) n ≡ lookup (evaluate σ s ∷ σ) n
      extended zero r = demanded ρ σ s (λ n r′ → agree n (bound r′))
      extended (suc n) r = agree n (under r)

  -- Keep the cells in a mask and put the unread value everywhere else.
  pick : Bool → V → V
  pick true x = x
  pick false x = unread

  restrict : (ℕ → Bool) → List V → List V
  restrict mask [] = []
  restrict mask (x ∷ xs) = pick (mask zero) x ∷ restrict (λ n → mask (suc n)) xs

  picked : ∀ {b} x → b ≡ true → pick b x ≡ x
  picked x refl = refl

  kept : ∀ mask ρ n → mask n ≡ true → lookup (restrict mask ρ) n ≡ lookup ρ n
  kept mask [] n read = refl
  kept mask (x ∷ xs) zero read = picked x read
  kept mask (x ∷ xs) (suc n) read = kept (λ k → mask (suc k)) xs n read

  restricted : ∀ mask ρ t → (∀ n → Reads t n → mask n ≡ true) →
    evaluate (restrict mask ρ) t ≡ evaluate ρ t
  restricted mask ρ t covers =
    demanded (restrict mask ρ) ρ t (λ n r → kept mask ρ n (covers n r))
