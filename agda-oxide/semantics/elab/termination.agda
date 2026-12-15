{-# OPTIONS --safe --without-K #-}

module termination where

open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A recursive call is accepted when an argument is a proper part of the
-- caller's pattern. On ℕ, "proper part" is the usual strict order, and the
-- reason this is enough is that the order is well-founded.

infix 4 _<_

data _<_ : ℕ → ℕ → Set where
  <-base : ∀ {n} → n < suc n
  <-step : ∀ {m n} → m < n → m < suc n

-- A field of a constructor is a proper part of the constructed value.
field<constructor : ∀ n → n < suc n
field<constructor n = <-base

-- A part of a part is a part.
<-trans : ∀ {l m n} → l < m → m < n → l < n
<-trans p <-base = <-step p
<-trans p (<-step q) = <-step (<-trans p q)

-- Matching deeper gives a smaller argument still.
deeper : ∀ n → n < suc (suc n)
deeper n = <-step <-base

-- Accessibility: every chain of proper parts below x is finite.
data Acc (x : ℕ) : Set where
  acc : (∀ y → y < x → Acc y) → Acc x

-- Nothing is a proper part of zero.
below-zero : ∀ y → y < zero → Acc y
below-zero y ()

-- Everything below suc n is n or below n.
below-suc : ∀ n → Acc n → ∀ y → y < suc n → Acc y
below-suc n a .n <-base = a
below-suc n (acc below) y (<-step p) = below y p

-- The order is well-founded, so recursion on proper parts terminates.
<-wf : ∀ n → Acc n
<-wf zero = acc below-zero
<-wf (suc n) = acc (below-suc n (<-wf n))

-- Recursion along the order: a function may call itself on smaller arguments.
recurse : (P : ℕ → Set) → (∀ x → (∀ y → y < x → P y) → P x) → ∀ x → Acc x → P x
recurse P step x (acc below) = step x (λ y p → recurse P step y (below y p))

fix : (P : ℕ → Set) → (∀ x → (∀ y → y < x → P y) → P x) → ∀ x → P x
fix P step x = recurse P step x (<-wf x)

-- The analysis of whole call graphs is specified in lib/size_change. The
-- native comparison works on values of every datatype, not only ℕ.

-- Decision 0746. An equation forced by an index can expose a point of
-- a higher inductive type. A path identifying that point and its field
-- rules out strict descent for any natural-valued measure.
module ForcedShape where
  open import Agda.Builtin.Maybe using (Maybe; nothing; just)

  data Impossible : Set where

  no-cycle : ∀ n → Acc n → n < n → Impossible
  no-cycle n (acc below) p = no-cycle n (below n p) p

  path-blocks : ∀ {A : Set} (size : A → ℕ) (point : A → A) (x : A) →
    point x ≡ x → size x < size (point x) → Impossible
  path-blocks size point x eq p rewrite eq = no-cycle (size x) (<-wf (size x)) p

  -- Model a single route through the fields of a forced shape.
  -- Ordinary constructors increase the measure by one. The measure
  -- at a higher point may be arbitrary, including the field's own.
  data Shape : Set where
    leaf : ℕ → Shape
    ordinary higher : Shape → Shape

  measure : (ℕ → ℕ) → Shape → ℕ
  measure h (leaf n) = n
  measure h (ordinary t) = suc (measure h t)
  measure h (higher t) = h (measure h t)

  -- A route may end at the opaque point, but cannot cross it.
  follow : ℕ → Shape → Maybe Shape
  follow zero t = just t
  follow (suc n) (leaf _) = nothing
  follow (suc n) (ordinary t) = follow n t
  follow (suc n) (higher _) = nothing

  sound : ∀ h n t u → follow (suc n) t ≡ just u → measure h u < measure h t
  sound h n (leaf _) u ()
  sound h zero (ordinary t) .t refl = <-base
  sound h (suc n) (ordinary t) u p = <-step (sound h n t u p)
  sound h n (higher _) u ()

  -- All outer ordinary steps survive, regardless of what is inside.
  surround : ℕ → Shape → Shape
  surround zero t = t
  surround (suc n) t = ordinary (surround n t)

  exposed : ∀ n t → follow n (surround n t) ≡ just t
  exposed zero t = refl
  exposed (suc n) t = exposed n t

  protected : ∀ n t → follow (suc n) (surround n (higher t)) ≡ nothing
  protected zero t = refl
  protected (suc n) t = protected n t

  outer-descent : ∀ h n t →
    measure h (higher t) < measure h (surround (suc n) (higher t))
  outer-descent h n t =
    sound h n (surround (suc n) (higher t)) (higher t) (exposed (suc n) (higher t))

  -- Even a single forced higher step would invalidate soundness.
  no-universal-step : (∀ h t → measure h t < measure h (higher t)) → Impossible
  no-universal-step step = no-cycle zero (<-wf zero) (step (λ n → n) (leaf zero))

module HiddenIndex where
  data Counter : ℕ → Set where
    finish : Counter zero
    step : {n : ℕ} → Counter n → Counter (suc n)

  copy : {n : ℕ} → Counter n → Counter n
  copy x = x

  -- Matching step gives the caller index suc n. The recursive call has n
  -- even though its explicit argument is an application.
  count : {n : ℕ} → Counter n → ℕ
  count finish = zero
  count (step rest) = suc (count (copy rest))

  example : count (step (step finish)) ≡ 2
  example = refl

module LiteralIndex where
  data Entry : ℕ → Set where
    low : Entry 0
    high : Entry 1_000_000_000

  value : (n : ℕ) → Entry n → ℕ
  value .0 low = 0
  value .1_000_000_000 high = value 0 low

  descends : value 1_000_000_000 high ≡ 0
  descends = refl

module ProjectionDescent where
  record More : Set
  data Many : Set

  record More where
    inductive
    constructor more
    field
      first : ℕ
      rest : Many

  data Many where
    done : Many
    next : More → Many
  open More using (rest)

  -- Taking the record field preserves size. The next pattern supplies the
  -- strict edge of the mutual recursion.
  count-more : More → ℕ
  count-many : Many → ℕ
  count-more xs = suc (count-many (xs .rest))
  count-many done = zero
  count-many (next xs) = count-more xs

  two : count-many (next (more zero (next (more zero done)))) ≡ 2
  two = refl

-- A function marked INLINE is looked through: [to] calls [go] with its own
-- argument once [sup ∘ go] is replaced by [λ x → sup (go x)], and a lambda
-- at the start of a body is one more parameter. Without the pragma the
-- call to [go] has no arguments to compare.
module InlinedComposition where
  infixr 9 _∘_
  _∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
  f ∘ g = λ x → f (g x)
  {-# INLINE _∘_ #-}

  data Tree : Set where
    leaf : Tree
    node : (ℕ → Tree) → Tree

  to : Tree → Tree
  go : Tree → ℕ → Tree
  to leaf = leaf
  to (node f) = (node ∘ go) (node f)
  go leaf _ = leaf
  go (node f) n = to (f n)

  size : Tree → ℕ
  size leaf = zero
  size (node f) = suc (size (f zero))

  _ : size (to (node λ _ → node λ _ → leaf)) ≡ 2
  _ = refl

------------------------------------------------------------------------
-- Inlining substitutes without capture or escape

-- `shift cutoff amount` adds `amount` to every variable at or above
-- `cutoff`, and `substitute count arguments body` replaces the `count`
-- outermost variables of `body`: under `depth` binders, an index at or
-- above `depth + count` loses `count`, an index in `[depth, depth + count)`
-- becomes `arguments.(count - 1 - (index - depth))` shifted by `depth`, and
-- a smaller index is bound inside. The model has one constructor per shape
-- of `Core.term` that the functions treat differently: variables, atoms
-- (definitions, constructors, metas, literals, Setω), a binder (lambda), a
-- binder with a domain (pi), application, and one child without a binder
-- (projection, Set and Prop levels). Arguments are a function from slot to
-- term. It proves that the array read stays inside `[0, count)`, that
-- substitution into a term weakened past the substituted variables gives
-- the term back, and that a body scoped over `count + n` variables and
-- arguments scoped over `n` give a result scoped over `n`: no argument
-- variable is captured and no substituted variable escapes. OCaml's `-`
-- matches `∸` here because the guards keep every difference nonnegative,
-- which the model assumes. This is not a refinement proof of
-- termination.ml.

module InlineSubstitution where
  open import Agda.Builtin.Nat using (_+_; _-_) renaming (_<_ to _<ᵇ_)
  open import Agda.Builtin.Bool using (Bool; true; false)

  data Term : Set where
    var : ℕ → Term
    atom : Term
    lam : Term → Term
    pi : Term → Term → Term
    app : Term → Term → Term
    un : Term → Term

  shift : ℕ → ℕ → Term → Term
  shift c a (var i) with i <ᵇ c
  ... | true = var i
  ... | false = var (i + a)
  shift c a atom = atom
  shift c a (lam b) = lam (shift (suc c) a b)
  shift c a (pi d b) = pi (shift c a d) (shift (suc c) a b)
  shift c a (app f x) = app (shift c a f) (shift c a x)
  shift c a (un t) = un (shift c a t)

  -- The slot of `arguments` read for variable i under `depth` binders.
  slot : (count depth i : ℕ) → ℕ
  slot count depth i = (count - 1) - (i - depth)

  module _ (count : ℕ) (arg : ℕ → Term) where
    go : ℕ → Term → Term
    go depth (var i) with i <ᵇ (depth + count)
    ... | false = var (i - count)
    ... | true with i <ᵇ depth
    ...   | true = var i
    ...   | false = shift 0 depth (arg (slot count depth i))
    go depth atom = atom
    go depth (lam b) = lam (go (suc depth) b)
    go depth (pi d b) = pi (go depth d) (go (suc depth) b)
    go depth (app f x) = app (go depth f) (go depth x)
    go depth (un t) = un (go depth t)

  substitute : ℕ → (ℕ → Term) → Term → Term
  substitute count arg body = go count arg 0 body

  ----------------------------------------------------------------------
  -- Arithmetic

  infix 4 _≤_
  data _≤_ : ℕ → ℕ → Set where
    z≤n : ∀ {n} → zero ≤ n
    s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

  cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl

  sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  subst : ∀ {A : Set} (P : A → Set) {x y} → x ≡ y → P x → P y
  subst P refl p = p

  ≤-refl : ∀ n → n ≤ n
  ≤-refl zero = z≤n
  ≤-refl (suc n) = s≤s (≤-refl n)

  ≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
  ≤-trans z≤n q = z≤n
  ≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

  ≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
  ≤-step z≤n = z≤n
  ≤-step (s≤s p) = s≤s (≤-step p)

  +-zero : ∀ n → n + 0 ≡ n
  +-zero zero = refl
  +-zero (suc n) = cong suc (+-zero n)

  +-suc : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc zero n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  +-comm : ∀ m n → m + n ≡ n + m
  +-comm zero n = sym (+-zero n)
  +-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

  +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  +-assoc zero b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  ≤-plus : ∀ m n → m ≤ m + n
  ≤-plus zero n = z≤n
  ≤-plus (suc m) n = s≤s (≤-plus m n)

  plus-≤ : ∀ k {m n} → m ≤ n → k + m ≤ k + n
  plus-≤ zero p = p
  plus-≤ (suc k) p = s≤s (plus-≤ k p)

  plus-≤⁻ : ∀ k {m n} → k + m ≤ k + n → m ≤ n
  plus-≤⁻ zero p = p
  plus-≤⁻ (suc k) (s≤s p) = plus-≤⁻ k p

  ≤-+ʳ : ∀ {m n} k → m ≤ n → m + k ≤ n + k
  ≤-+ʳ {m} {n} k p = subst (λ x → x ≤ n + k) (+-comm k m)
    (subst (λ x → k + m ≤ x) (+-comm k n) (plus-≤ k p))

  +∸ : ∀ m n → (m + n) - n ≡ m
  +∸ m zero = +-zero m
  +∸ m (suc n) = trans (cong (_- suc n) (+-suc m n)) (+∸ m n)

  ∸-≤ : ∀ m n → m - n ≤ m
  ∸-≤ m zero = ≤-refl m
  ∸-≤ zero (suc n) = z≤n
  ∸-≤ (suc m) (suc n) = ≤-step (∸-≤ m n)

  data Difference (m n : ℕ) : Set where
    by : ∀ k → n ≡ m + k → Difference m n

  difference : ∀ {m n} → m ≤ n → Difference m n
  difference {n = n} z≤n = by n refl
  difference (s≤s p) with difference p
  ... | by k same = by k (cong suc same)

  +∸ˡ : ∀ m k → (m + k) - m ≡ k
  +∸ˡ zero k = refl
  +∸ˡ (suc m) k = +∸ˡ m k

  <ᵇ-true : ∀ m n → (m <ᵇ n) ≡ true → suc m ≤ n
  <ᵇ-true zero (suc n) p = s≤s z≤n
  <ᵇ-true (suc m) (suc n) p = s≤s (<ᵇ-true m n p)

  <ᵇ-false : ∀ m n → (m <ᵇ n) ≡ false → n ≤ m
  <ᵇ-false m zero p = z≤n
  <ᵇ-false (suc m) (suc n) p = s≤s (<ᵇ-false m n p)

  <-<ᵇ : ∀ m n → suc m ≤ n → (m <ᵇ n) ≡ true
  <-<ᵇ zero (suc n) p = refl
  <-<ᵇ (suc m) (suc n) (s≤s p) = <-<ᵇ m n p

  ≥-<ᵇ : ∀ m n → n ≤ m → (m <ᵇ n) ≡ false
  ≥-<ᵇ m zero p = refl
  ≥-<ᵇ (suc m) (suc n) (s≤s p) = ≥-<ᵇ m n p

  ----------------------------------------------------------------------
  -- The argument read stays inside the array

  slot-inside : ∀ count depth i → depth ≤ i → suc i ≤ depth + count →
    suc (slot count depth i) ≤ count
  slot-inside count depth i low high with difference low
  ... | by j refl rewrite +∸ˡ depth j with plus-≤⁻ depth (subst (_≤ depth + count) (sym (+-suc depth j)) high)
  ...   | below with count
  ...     | suc c = s≤s (∸-≤ c j)
  slot-inside count depth i low high | by j refl | () | zero

  ----------------------------------------------------------------------
  -- Substituting into a weakened term gives it back

  cong₂ : ∀ {A B C : Set} (f : A → B → C) {a b x y} → a ≡ b → x ≡ y → f a x ≡ f b y
  cong₂ f refl refl = refl

  shift-zero : ∀ c t → shift c 0 t ≡ t
  shift-zero c (var i) with i <ᵇ c
  ... | true = refl
  ... | false = cong var (+-zero i)
  shift-zero c atom = refl
  shift-zero c (lam b) = cong lam (shift-zero (suc c) b)
  shift-zero c (pi d b) = cong₂ pi (shift-zero c d) (shift-zero (suc c) b)
  shift-zero c (app f x) = cong₂ app (shift-zero c f) (shift-zero c x)
  shift-zero c (un t) = cong un (shift-zero c t)

  go-shift : ∀ count arg depth t → go count arg depth (shift depth count t) ≡ t
  go-shift count arg depth (var i) with i <ᵇ depth in lt
  ... | true
    rewrite <-<ᵇ i (depth + count) (≤-trans (<ᵇ-true i depth lt) (≤-plus depth count)) | lt = refl
  ... | false
    rewrite ≥-<ᵇ (i + count) (depth + count) (≤-+ʳ count (<ᵇ-false i depth lt)) =
    cong var (+∸ i count)
  go-shift count arg depth atom = refl
  go-shift count arg depth (lam b) = cong lam (go-shift count arg (suc depth) b)
  go-shift count arg depth (pi d b) =
    cong₂ pi (go-shift count arg depth d) (go-shift count arg (suc depth) b)
  go-shift count arg depth (app f x) =
    cong₂ app (go-shift count arg depth f) (go-shift count arg depth x)
  go-shift count arg depth (un t) = cong un (go-shift count arg depth t)

  -- Inlining a body that does not use its parameters leaves it unchanged.
  substitute-weakened : ∀ count arg t → substitute count arg (shift 0 count t) ≡ t
  substitute-weakened count arg t = go-shift count arg 0 t

  ----------------------------------------------------------------------
  -- Scope is preserved

  data Scoped (n : ℕ) : Term → Set where
    var : ∀ {i} → suc i ≤ n → Scoped n (var i)
    atom : Scoped n atom
    lam : ∀ {b} → Scoped (suc n) b → Scoped n (lam b)
    pi : ∀ {d b} → Scoped n d → Scoped (suc n) b → Scoped n (pi d b)
    app : ∀ {f x} → Scoped n f → Scoped n x → Scoped n (app f x)
    un : ∀ {t} → Scoped n t → Scoped n (un t)

  shift-scoped : ∀ c a {m t} → Scoped m t → Scoped (m + a) (shift c a t)
  shift-scoped c a {m} {var i} (var below) with i <ᵇ c
  ... | true = var (≤-trans below (≤-plus m a))
  ... | false = var (≤-+ʳ a below)
  shift-scoped c a atom = atom
  shift-scoped c a (lam b) = lam (shift-scoped (suc c) a b)
  shift-scoped c a (pi d b) = pi (shift-scoped c a d) (shift-scoped (suc c) a b)
  shift-scoped c a (app f x) = app (shift-scoped c a f) (shift-scoped c a x)
  shift-scoped c a (un t) = un (shift-scoped c a t)

  -- An outer variable loses exactly the substituted count.
  outer-below : ∀ depth count n i → depth + count ≤ i → suc i ≤ depth + (count + n) →
    suc (i - count) ≤ depth + n
  outer-below depth count n i low high with difference low
  ... | by j refl =
    subst (λ x → suc x ≤ depth + n) (sym moved)
      (plus-≤⁻ count (subst₂ (λ x y → x ≤ y) (lhs) (rhs) high))
    where
    subst₂ : ∀ {A B : Set} (P : A → B → Set) {a b x y} → a ≡ b → x ≡ y → P a x → P b y
    subst₂ P refl refl p = p
    moved : ((depth + count) + j) - count ≡ depth + j
    moved = trans (cong (_- count) (trans (+-assoc depth count j)
              (trans (cong (depth +_) (+-comm count j)) (sym (+-assoc depth j count)))))
              (+∸ (depth + j) count)
    lhs : suc ((depth + count) + j) ≡ count + suc (depth + j)
    lhs = trans (cong suc (trans (+-assoc depth count j)
            (trans (cong (depth +_) (+-comm count j)) (trans (sym (+-assoc depth j count))
              (+-comm (depth + j) count)))))
            (sym (+-suc count (depth + j)))
    rhs : depth + (count + n) ≡ count + (depth + n)
    rhs = trans (sym (+-assoc depth count n))
            (trans (cong (_+ n) (+-comm depth count)) (+-assoc count depth n))

  go-scoped : ∀ count arg n depth t → (∀ k → suc k ≤ count → Scoped n (arg k)) →
    Scoped (depth + (count + n)) t → Scoped (depth + n) (go count arg depth t)
  go-scoped count arg n depth (var i) args (var below) with i <ᵇ (depth + count) in inner
  ... | false = var (outer-below depth count n i (<ᵇ-false i (depth + count) inner) below)
  ... | true with i <ᵇ depth in bound
  ...   | true = var (≤-trans (<ᵇ-true i depth bound) (≤-plus depth n))
  ...   | false =
    subst (λ x → Scoped x (shift 0 depth (arg (slot count depth i)))) (+-comm n depth)
      (shift-scoped 0 depth (args (slot count depth i)
        (slot-inside count depth i (<ᵇ-false i depth bound) (<ᵇ-true i (depth + count) inner))))
  go-scoped count arg n depth atom args atom = atom
  go-scoped count arg n depth (lam b) args (lam s) = lam (go-scoped count arg n (suc depth) b args s)
  go-scoped count arg n depth (pi d b) args (pi sd sb) =
    pi (go-scoped count arg n depth d args sd) (go-scoped count arg n (suc depth) b args sb)
  go-scoped count arg n depth (app f x) args (app sf sx) =
    app (go-scoped count arg n depth f args sf) (go-scoped count arg n depth x args sx)
  go-scoped count arg n depth (un t) args (un s) = un (go-scoped count arg n depth t args s)

  -- A body over `count` parameters and `n` outer variables, with arguments
  -- over the `n` outer variables, gives a term over those `n` variables.
  substitute-scoped : ∀ count arg n body → (∀ k → suc k ≤ count → Scoped n (arg k)) →
    Scoped (count + n) body → Scoped n (substitute count arg body)
  substitute-scoped count arg n body args scoped = go-scoped count arg n 0 body args scoped

  ----------------------------------------------------------------------
  -- `occurs` decides whether an argument survives substitution

  -- `unfold_inline` refuses to substitute when an argument holding a call
  -- would be dropped, judged by `occurs count index body`, which looks for
  -- the variable `depth + count - 1 - index`. For `index < count` this is
  -- exactly the variable whose slot is `index`: if `occurs` is false, the
  -- result does not depend on that argument; if it is true, the result
  -- contains the argument, shifted under the binders above it. So an
  -- inlined argument either stays visible or was refused.

  open import Agda.Builtin.Nat using (_==_)

  _∨_ : Bool → Bool → Bool
  true ∨ b = true
  false ∨ b = b

  occurs : (count index depth : ℕ) → Term → Bool
  occurs count index depth (var found) = found == ((depth + count) - 1) - index
  occurs count index depth atom = false
  occurs count index depth (lam b) = occurs count index (suc depth) b
  occurs count index depth (pi d b) = occurs count index depth d ∨ occurs count index (suc depth) b
  occurs count index depth (app f x) = occurs count index depth f ∨ occurs count index depth x
  occurs count index depth (un t) = occurs count index depth t

  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  ==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
  ==-sound zero zero p = refl
  ==-sound (suc m) (suc n) p = cong suc (==-sound m n p)

  ∸-+ : ∀ d c k → k ≤ c → (d + c) - k ≡ d + (c - k)
  ∸-+ d c zero p = refl
  ∸-+ d (suc c) (suc k) (s≤s p) = trans (cong (_- suc k) (+-suc d c)) (∸-+ d c k p)

  ∸-∸ : ∀ c k → k ≤ c → c - (c - k) ≡ k
  ∸-∸ c zero p = n∸n c
    where
    n∸n : ∀ n → n - n ≡ 0
    n∸n zero = refl
    n∸n (suc n) = n∸n n
  ∸-∸ (suc c) (suc k) (s≤s p) = trans (∸-suc c (c - k) (∸-≤ c k)) (cong suc (∸-∸ c k p))
    where
    ∸-suc : ∀ n m → m ≤ n → suc n - m ≡ suc (n - m)
    ∸-suc n zero q = refl
    ∸-suc (suc n) (suc m) (s≤s q) = ∸-suc n m q

  data Σ′ (A B C : Set) : Set where
    triple : A → B → C → Σ′ A B C

  data Either (A B : Set) : Set where
    left : A → Either A B
    right : B → Either A B

  -- The variable `occurs` looks for, when `index < count`.
  found : (count index depth : ℕ) → ℕ
  found count index depth = ((depth + count) - 1) - index

  found-at : ∀ c index depth → index ≤ c → found (suc c) index depth ≡ depth + (c - index)
  found-at c index depth p =
    trans (cong (λ x → (x - 1) - index) (+-suc depth c)) (∸-+ depth c index p)

  -- The found variable reads the argument at `index` …
  found-slot : ∀ c index depth → index ≤ c →
    Σ′ (depth ≤ found (suc c) index depth)
      (suc (found (suc c) index depth) ≤ depth + suc c)
      (slot (suc c) depth (found (suc c) index depth) ≡ index)
  found-slot c index depth p rewrite found-at c index depth p =
    triple (≤-plus depth (c - index))
      (subst (suc (depth + (c - index)) ≤_) (sym (+-suc depth c))
        (s≤s (plus-≤ depth (∸-≤ c index))))
      (trans (cong (c -_) (+∸ˡ depth (c - index))) (∸-∸ c index p))

  -- … and it is the only variable in range that does.
  slot-found : ∀ c index depth i → depth ≤ i → suc i ≤ depth + suc c →
    slot (suc c) depth i ≡ index → i ≡ found (suc c) index depth
  slot-found c index depth i low high read with difference low
  ... | by j refl rewrite +∸ˡ depth j =
    trans (cong (depth +_) (trans (sym (∸-∸ c j j≤c)) (cong (c -_) read)))
      (sym (found-at c index depth (subst (_≤ c) read (∸-≤ c j))))
    where
    unsuc : ∀ {a b} → suc a ≤ suc b → a ≤ b
    unsuc (s≤s q) = q
    j≤c : j ≤ c
    j≤c = plus-≤⁻ depth (unsuc (subst (suc (depth + j) ≤_) (+-suc depth c) high))

  ∨-left : ∀ a b → (a ∨ b) ≡ false → a ≡ false
  ∨-left false b p = refl

  ∨-right : ∀ a b → (a ∨ b) ≡ false → b ≡ false
  ∨-right false b p = p

  data ⊥ : Set where

  true≢false : true ≡ false → ⊥
  true≢false ()

  -- If `occurs` is false, the argument at `index` is never read.
  go-ignores : ∀ c arg arg′ index depth t → index ≤ c →
    occurs (suc c) index depth t ≡ false →
    (∀ k → (k == index) ≡ false → arg k ≡ arg′ k) →
    go (suc c) arg depth t ≡ go (suc c) arg′ depth t
  go-ignores c arg arg′ index depth (var i) p absent agree
    with i <ᵇ (depth + suc c) in inner
  ... | false = refl
  ... | true with i <ᵇ depth in bound
  ...   | true = refl
  ...   | false with slot (suc c) depth i == index in read
  ...     | false = cong (shift 0 depth) (agree _ read)
  ...     | true
    with true≢false (trans (sym (trans (cong (i ==_)
           (sym (slot-found c index depth i (<ᵇ-false i depth bound)
             (<ᵇ-true i (depth + suc c) inner) (==-sound _ index read))))
           (==-refl i))) absent)
  ...       | ()
  go-ignores c arg arg′ index depth atom p absent agree = refl
  go-ignores c arg arg′ index depth (lam b) p absent agree =
    cong lam (go-ignores c arg arg′ index (suc depth) b p absent agree)
  go-ignores c arg arg′ index depth (pi d b) p absent agree =
    cong₂ pi (go-ignores c arg arg′ index depth d p (∨-left _ _ absent) agree)
      (go-ignores c arg arg′ index (suc depth) b p (∨-right _ _ absent) agree)
  go-ignores c arg arg′ index depth (app f x) p absent agree =
    cong₂ app (go-ignores c arg arg′ index depth f p (∨-left _ _ absent) agree)
      (go-ignores c arg arg′ index depth x p (∨-right _ _ absent) agree)
  go-ignores c arg arg′ index depth (un t) p absent agree =
    cong un (go-ignores c arg arg′ index depth t p absent agree)

  -- A subterm relation, to say where an argument ends up.
  data _⊑_ (u : Term) : Term → Set where
    here : u ⊑ u
    in-lam : ∀ {b} → u ⊑ b → u ⊑ lam b
    in-domain : ∀ {d b} → u ⊑ d → u ⊑ pi d b
    in-codomain : ∀ {d b} → u ⊑ b → u ⊑ pi d b
    in-function : ∀ {f x} → u ⊑ f → u ⊑ app f x
    in-argument : ∀ {f x} → u ⊑ x → u ⊑ app f x
    in-child : ∀ {t} → u ⊑ t → u ⊑ un t

  open import Agda.Builtin.Sigma using (Σ; _,_)

  ∨-true : ∀ a b → (a ∨ b) ≡ true → Either (a ≡ true) (b ≡ true)
  ∨-true true b p = left refl
  ∨-true false b p = right p

  -- If `occurs` is true, the result contains the argument at `index`,
  -- shifted under the binders above the place it was substituted.
  go-keeps : ∀ c arg index depth t → index ≤ c →
    occurs (suc c) index depth t ≡ true →
    Σ ℕ (λ e → shift 0 e (arg index) ⊑ go (suc c) arg depth t)
  go-keeps c arg index depth (var i) p present
    with ==-sound i (found (suc c) index depth) present
  ... | refl with found-slot c index depth p
  ...   | triple low high read
    rewrite <-<ᵇ (found (suc c) index depth) (depth + suc c) high
          | ≥-<ᵇ (found (suc c) index depth) depth low | read = depth , here
  go-keeps c arg index depth atom p ()
  go-keeps c arg index depth (lam b) p present with go-keeps c arg index (suc depth) b p present
  ... | e , inside = e , in-lam inside
  go-keeps c arg index depth (pi d b) p present with ∨-true _ _ present
  ... | left now with go-keeps c arg index depth d p now
  ...   | e , inside = e , in-domain inside
  go-keeps c arg index depth (pi d b) p present | right later
    with go-keeps c arg index (suc depth) b p later
  ... | e , inside = e , in-codomain inside
  go-keeps c arg index depth (app f x) p present with ∨-true _ _ present
  ... | left now with go-keeps c arg index depth f p now
  ...   | e , inside = e , in-function inside
  go-keeps c arg index depth (app f x) p present | right later
    with go-keeps c arg index depth x p later
  ... | e , inside = e , in-argument inside
  go-keeps c arg index depth (un t) p present with go-keeps c arg index depth t p present
  ... | e , inside = e , in-child inside

  -- At the top: an argument `occurs` rejects does not matter, and one it
  -- accepts appears in the inlined term.
  substitute-ignores : ∀ c arg arg′ index body → index ≤ c →
    occurs (suc c) index 0 body ≡ false →
    (∀ k → (k == index) ≡ false → arg k ≡ arg′ k) →
    substitute (suc c) arg body ≡ substitute (suc c) arg′ body
  substitute-ignores c arg arg′ index body = go-ignores c arg arg′ index 0 body

  substitute-keeps : ∀ c arg index body → index ≤ c →
    occurs (suc c) index 0 body ≡ true →
    Σ ℕ (λ e → shift 0 e (arg index) ⊑ substitute (suc c) arg body)
  substitute-keeps c arg index body = go-keeps c arg index 0 body

------------------------------------------------------------------------
-- Reducing away a call whose arguments select a non-recursive clause

-- Agda's termination checker replaces a call to a function of the
-- component by the right side of the clause its arguments select, when
-- that clause mentions no function of the component (decision 0592). In
--   f zero = 0; f (suc zero) = 0; f (suc (suc n)) = f 0
-- the call `f 0` selects `f zero = 0`. The function defined without the
-- call, by recursion on proper parts, satisfies every clause, the one with
-- the call included, so the definition with the call denotes it. This is a
-- specification example, not a proof that termination.ml reduces only such
-- calls.

module ReduceAway where
  step : ∀ x → (∀ y → y < x → ℕ) → ℕ
  step zero _ = 0
  step (suc zero) _ = 0
  step (suc (suc n)) _ = 0

  f : ℕ → ℕ
  f = fix (λ _ → ℕ) step

  f-zero : f zero ≡ 0
  f-zero = refl

  f-one : f (suc zero) ≡ 0
  f-one = refl

  f-call : ∀ n → f (suc (suc n)) ≡ f zero
  f-call n = refl

------------------------------------------------------------------------
-- Productivity: a guarded corecursive equation has exactly one solution

-- A stream is modelled by its elements, ℕ → A, so every stream in the
-- model is total. A corecursive definition `xs = F xs` is guarded when F
-- is contractive: if xs and ys agree on their first n elements, F xs and
-- F ys agree on their first n + 1. A call under a constructor, as in
-- `nats = 0 ∷ map suc nats`, is guarded in this sense; a call under a
-- destructor, as in `xs = 0 ∷ tail xs`, which Agda's guardedness check
-- refuses (decision 0494), is not.
--
-- `Fix` proves that a guarded equation over an inhabited A has a solution,
-- `solution`, built from finite unfoldings (`fixed`), and that any two
-- solutions agree everywhere (`unique`). So guarded corecursion denotes
-- exactly one total stream. `Unguarded` shows that `xs = 0 ∷ tail xs` has two
-- different solutions. `Delay` models the musical ∞ as a record without
-- eta: `♭ (♯ x)` reduces to x, and `♯ (♭ t)` does not reduce to t.
--
-- The model omits how guardedness is checked syntactically (call
-- matrices and the guardedness parameter of decision 0494), dependent and
-- indexed coinductive types, copatterns, and sizes. It is a specification
-- proof about the stream model, not a proof that `termination.ml` accepts
-- only contractive definitions.
module Productivity where
  open import Agda.Builtin.Nat using (_+_)

  record Σ (A : Set) (B : A → Set) : Set where
    constructor _,_
    field
      fst : A
      snd : B fst

  sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl

  +-zero : ∀ i → i + zero ≡ i
  +-zero zero = refl
  +-zero (suc i) = cong suc (+-zero i)

  +-suc : ∀ i j → i + suc j ≡ suc (i + j)
  +-suc zero j = refl
  +-suc (suc i) j = cong suc (+-suc i j)

  -- i < n leaves room for the elements after i.
  below : ∀ {i n} → i < n → Σ ℕ (λ j → n ≡ suc (i + j))
  below {i} <-base = zero , cong suc (sym (+-zero i))
  below {i} (<-step lt) with below lt
  ... | j , refl = suc j , cong suc (sym (+-suc i j))

  suc-< : ∀ {i n} → suc i < n → i < n
  suc-< <-base = <-step <-base
  suc-< (<-step lt) = <-step (suc-< lt)

  pred-< : ∀ {i n} → suc i < suc n → i < n
  pred-< <-base = <-base
  pred-< (<-step lt) = suc-< lt

  Stream : Set → Set
  Stream A = ℕ → A

  infixr 5 _∷_

  _∷_ : ∀ {A : Set} → A → Stream A → Stream A
  (x ∷ xs) zero = x
  (x ∷ xs) (suc i) = xs i

  tail : ∀ {A : Set} → Stream A → Stream A
  tail xs i = xs (suc i)

  map : ∀ {A B : Set} → (A → B) → Stream A → Stream B
  map f xs i = f (xs i)

  -- xs and ys agree on their first n elements.
  Agree : ∀ {A : Set} → ℕ → Stream A → Stream A → Set
  Agree n xs ys = ∀ {i} → i < n → xs i ≡ ys i

  Guarded : ∀ {A : Set} → (Stream A → Stream A) → Set
  Guarded {A} F = ∀ {n} {xs ys : Stream A} → Agree n xs ys → Agree (suc n) (F xs) (F ys)

  module Fix {A : Set} (d : A) (F : Stream A → Stream A) (guarded : Guarded F) where
    -- k unfoldings of the equation, starting anywhere.
    approx : ℕ → Stream A
    approx zero _ = d
    approx (suc k) = F (approx k)

    -- Element i is settled after i + 1 unfoldings.
    solution : Stream A
    solution i = approx (suc i) i

    stable : ∀ k j → Agree k (approx k) (approx (k + j))
    stable zero j ()
    stable (suc k) j = guarded (stable k j)

    solution-agree : ∀ n → Agree n solution (approx n)
    solution-agree n {i} lt with below lt
    ... | j , refl = stable (suc i) j <-base

    fixed : ∀ i → F solution i ≡ solution i
    fixed i = guarded (solution-agree i) <-base

    unique : ∀ (xs ys : Stream A) → (∀ i → F xs i ≡ xs i) → (∀ i → F ys i ≡ ys i) →
      ∀ i → xs i ≡ ys i
    unique xs ys fx fy i = all (suc i) <-base
      where
        all : ∀ n → Agree n xs ys
        all zero ()
        all (suc n) {k} lt = trans (sym (fx k)) (trans (guarded (all n) lt) (fy k))

  -- `nats = 0 ∷ map suc nats` is guarded, and its solution counts.
  module Nats where
    step : Stream ℕ → Stream ℕ
    step xs = 0 ∷ map suc xs

    guarded : Guarded step
    guarded same {zero} _ = refl
    guarded same {suc i} lt = cong suc (same (pred-< lt))

    open Fix 0 step guarded using (solution)

    _ : solution 3 ≡ 3
    _ = refl

  -- `xs = 0 ∷ tail xs` leaves every later element open.
  module Unguarded where
    step : Stream ℕ → Stream ℕ
    step xs = 0 ∷ tail xs

    zeros : Stream ℕ
    zeros _ = 0

    zero-ones : Stream ℕ
    zero-ones = 0 ∷ λ _ → 1

    zeros-fixed : ∀ i → step zeros i ≡ zeros i
    zeros-fixed zero = refl
    zeros-fixed (suc i) = refl

    zero-ones-fixed : ∀ i → step zero-ones i ≡ zero-ones i
    zero-ones-fixed zero = refl
    zero-ones-fixed (suc i) = refl

    data Empty : Set where

    differ : zeros 1 ≡ zero-ones 1 → Empty
    differ ()

    not-guarded : Guarded step → Empty
    not-guarded guarded =
      differ (Fix.unique 0 step guarded zeros zero-ones zeros-fixed zero-ones-fixed 1)

  -- The musical ∞ as a record without eta.
  module Delay where
    record ∞ (A : Set) : Set where
      no-eta-equality
      constructor delay
      field
        force : A

    ♯_ : ∀ {A : Set} → A → ∞ A
    ♯ x = delay x

    ♭ : ∀ {A : Set} → ∞ A → A
    ♭ = ∞.force

    flat-sharp : ∀ {A : Set} (x : A) → ♭ (♯ x) ≡ x
    flat-sharp x = refl

-- In a finite observation of a coinductive value, producing one more
-- field than the call consumes leaves a strictly smaller observation.
-- An interval pattern changes neither depth. Observing one matching
-- projection cancels the guard, even across interval applications.
module GuardDepth where
  open import Agda.Builtin.Nat using (_+_)

  remaining : ∀ produced consumed budget →
    consumed < produced → consumed + budget < produced + budget
  remaining (suc produced) .produced budget <-base = <-base
  remaining (suc produced) consumed budget (<-step p) =
    <-step (remaining produced consumed budget p)

  cancel : ∀ depth budget → depth + budget < depth + budget →
    ForcedShape.Impossible
  cancel depth budget = ForcedShape.no-cycle (depth + budget) (<-wf (depth + budget))

-- Model the two endpoint equations propositionally. Evaluating the
-- selected coordinate preserves the field's depth. The node supplies
-- the only strict step.
module PathField (I : Set) (i0 i1 : I) where
  data Tree : Set where
    leaf : Tree
    node : (f g : ℕ → Tree) (p : I → Tree) →
           p i0 ≡ f zero → p i1 ≡ g zero → Tree

  depth : Tree → I → ℕ
  depth leaf i = zero
  depth (node f g p _ _) i = suc (depth (p i) i)

  descends : ∀ f g p left right i →
    depth (p i) i < depth (node f g p left right) i
  descends f g p left right i = <-base

-- Project the set of mentioned mutual members onto one fixed name.
-- A lookup window may miss any number of opportunities for reuse.
-- A hit needs a completed visit to the same subtree and evidence
-- that the current set still contains everything found then.
module MemberVisits where
  data Mark : Set where
    absent present : Mark

  data Tree : Set where
    other member : Tree
    app : Tree → Tree → Tree

  scan : Tree → Mark → Mark
  scan other s = s
  scan member s = present
  scan (app f x) s = scan x (scan f s)

  preserved : ∀ t → scan t present ≡ present
  preserved other = refl
  preserved member = refl
  preserved (app f x) rewrite preserved f = preserved x

  data Includes : Mark → Mark → Set where
    empty : ∀ {s} → Includes s absent
    kept : Includes present present

  data Visit : Tree → Mark → Mark → Set where
    ignore : ∀ {s} → Visit other s s
    record-member : ∀ {s} → Visit member s present
    descend : ∀ {f x a b c} →
      Visit f a b → Visit x b c → Visit (app f x) a c
    reuse : ∀ {t a b c} → Visit t a b → Includes c b → Visit t c c

  stable : ∀ t {a b c} → scan t a ≡ b → Includes c b → scan t c ≡ c
  stable t {absent} {absent} {absent} eq empty = eq
  stable t {present} {absent} {absent} eq empty
    with scan t present | preserved t
  ... | .present | refl with eq
  ... | ()
  stable t {c = present} _ _ = preserved t

  agrees : ∀ {t a b} → Visit t a b → scan t a ≡ b
  agrees ignore = refl
  agrees record-member = refl
  agrees (descend left right) rewrite agrees left = agrees right
  agrees (reuse {t} earlier included) = stable t (agrees earlier) included
