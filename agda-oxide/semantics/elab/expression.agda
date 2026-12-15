{-# OPTIONS --safe --without-K #-}

module expression where

open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- The second operand determines the family of the first operand's
-- record pattern. The equality then determines its first field.
module RecordPattern where
  apply : {P : ℕ → Set} → (Σ ℕ P → ℕ) → Σ ℕ P → ℕ
  apply f pair = f pair

  witness : Σ ℕ (λ n → n ≡ zero)
  witness = zero , refl

  result : ℕ
  result = (apply (λ { (_ , refl) → 1 })) witness

  computes : result ≡ 1
  computes = refl

module ArrowScope where
  open import Agda.Builtin.Bool using (Bool; true)
  record R : Set where
    no-eta-equality
    field get : Bool
  open R using (get)

  data Stamp (r : R) : Bool → Set where
    yes : Stamp r true

  test : (f : Bool → Bool) (x : Bool) → f x ≡ true →
         Stamp (λ where .get → x) (f x)
  test f x eq with f x
  test f x refl | true = yes

  computes : (x : Bool) → test (λ _ → true) x refl ≡ yes
  computes x = refl

module InferredRecord where
  module Qualified where
    record Witness (A : Set) : Set where
      field
        element : A
        equality : element ≡ element

  example : Qualified.Witness ℕ
  example = witness
    where witness = record { element = 3 ; equality = refl }

  computes : Qualified.Witness.element example ≡ 3
  computes = refl

module RecordUpdates where
  record Pair (A : Set) : Set where
    field first second : A

  make : ℕ → Pair ℕ
  make n = record { first = n ; second = 7 }

  replace-first : ℕ → Pair ℕ
  replace-first n = record (make n) { first = 1 }

  replaced : (n : ℕ) → Pair.first (replace-first n) ≡ 1
  replaced n = refl

  retained : (n : ℕ) → Pair.second (replace-first n) ≡ 7
  retained n = refl

  data Size : ℕ → Set where
    here : (n : ℕ) → Size n

  record Sized : Set where
    field
      {length} : ℕ
      size : Size length

  original : Sized
  original = record { size = here 2 }

  short : Sized
  short = record original { size = here 1 }

  inferred-index : Sized.length short ≡ 1
  inferred-index = refl

  repeat : ℕ → Pair ℕ
  repeat zero = make 0
  repeat (suc n) = record (repeat n) { first = n }

  retained-by-recursion : Pair.second (repeat 2) ≡ 7
  retained-by-recursion = refl

module InferredRecordInstance where
  record Box : Set where
    constructor box
    field
      ⦃ chosen ⦄ : ℕ
      value : ℕ

  instance
    current : ℕ
    current = 1

  original : Box
  original = box ⦃ 2 ⦄ 3

  inferred-instance : Box.chosen (record original { value = 4 }) ≡ 1
  inferred-instance = refl

module InferredLocal where
  id : {A : Set} → A → A
  id x = x

  apply-first : List (ℕ → ℕ) → ℕ
  apply-first [] = zero
  apply-first (f ∷ _) = f 4

  value : ℕ
  value = let functions = id ∷ [] in apply-first functions

  computed : value ≡ 4
  computed = refl

mixed-radices : 0x3_E8 + 0b1_1000 ≡ 1_024
mixed-radices = refl

match-hex : ℕ → ℕ
match-hex 0xA = 1
match-hex _   = 0

matching-radices : match-hex 0b1010 ≡ 1
matching-radices = refl

-- A binder that takes apart a dependent pair reduces to its projection
-- even while the pair is a variable.
second : (A : Set) (B : A → Set) (p : Σ A B) → B (fst p)
second = λ A B (_ , y) → y

second-projection :
  (A : Set) (B : A → Set) (p : Σ A B) → second A B p ≡ snd p
second-projection A B p = refl

at-two : ({n : ℕ} → ℕ) → ℕ
at-two f = f {2}

hidden-pattern : at-two (λ { {zero} → 0 ; {suc n} → n }) ≡ 1
hidden-pattern = refl

-- Both split variables have an unknown carrier until the later operands
-- determine it. The inferred clause function still reduces on two inputs.
module HiddenSplits where
  apply : {A : Set} → ({x y : A} → x ≡ x) → (x y : A) → x ≡ x
  apply f n m = f {n} {m}

  witness : (n m : ℕ) → n ≡ n
  witness n m = apply
    (λ { {zero} {zero} → refl
       ; {zero} {suc y} → refl
       ; {suc x} {zero} → refl
       ; {suc x} {suc y} → refl })
    n m

  computes : ∀ n m → witness (suc n) (suc m) ≡ refl
  computes n m = refl

at-zero : ({n : ℕ} → ℕ → ℕ) → ℕ
at-zero f = f {2} 0

omitted-pattern : at-zero (λ { zero → 1 ; (suc n) → n }) ≡ 1
omitted-pattern = refl

-- The operators are arbitrary parameters. These equations fix the grouping
-- and the scope of the name introduced by each ordinary bind.
module _ (_>>=_ : ℕ → (ℕ → ℕ) → ℕ) (_>>_ : ℕ → ℕ → ℕ) where

  do-binds-and-sequences : (n : ℕ) →
    (do
      n ← suc n
      3
      x <- suc n
      _ ← 9
      n + x) ≡
    _>>=_ (suc n) (λ y → _>>_ 3 (_>>=_ (suc y) (λ x → _>>=_ 9 (λ _ → y + x))))
  do-binds-and-sequences n = refl

do-terminal-expression : (n : ℕ) → (do n) ≡ n
do-terminal-expression n = refl

-- Two instances can supply bind and both operations. The result chooses
-- the same monad for all three before the hidden argument is looked up.
module NamedContinuation where
  open import Agda.Primitive using (Setω)
  record Monad (M : ∀ {ℓ} → Set ℓ → Set ℓ) : Setω where
    field _>>=_ : ∀ {a b} {A : Set a} {B : Set b} → M A → (A → M B) → M B
  open Monad ⦃ ... ⦄ using (_>>=_)

  record Ops (M : ∀ {ℓ} → Set ℓ → Set ℓ) : Setω where
    field
      get : ∀ {a} {A : Set a} → ℕ → M A
      put : ∀ {a} {A : Set a} → A → M ℕ
  open Ops ⦃ ... ⦄ using (get; put)

  module _ {M : ∀ {ℓ} → Set ℓ → Set ℓ} ⦃ bind : Monad M ⦄ ⦃ actions : Ops M ⦄
           {N : ∀ {ℓ} → Set ℓ → Set ℓ} ⦃ _ : Monad N ⦄ ⦃ _ : Ops N ⦄
           {a b} (A : Set a) (B : A → Set b) where
    demo : ℕ → A → M ℕ
    demo m x = do
      f ← get {A = ∀ {y : A} → B y} m
      put (f {y = x})

    resolves : (n : ℕ) (x : A) →
      demo n x ≡ Monad._>>=_ bind (Ops.get actions {A = ∀ {y : A} → B y} n)
        (λ f → Ops.put actions (f {y = x}))
    resolves n x = refl

module LeftFixity where
  infixl 1 _>>_

  _>>_ : ℕ → ℕ → ℕ
  x >> y = suc x

  do-keeps-its-grouping : (do
    1
    2
    3) ≡ 2
  do-keeps-its-grouping = refl

module OperatorShadowing where
  _>>=_ : {A B : Set} → A → (A → B) → B
  x >>= k = k x

  _>>_ : ℕ → ℕ → ℕ
  x >> y = x + y

  sequence-shadowing : (do
    _>>_ ← (λ (_ _ : ℕ) → 7)
    1
    2) ≡ 7
  sequence-shadowing = refl

  bind-shadowing : (do
    _>>=_ ← (λ (_ : ℕ) (_ : ℕ → ℕ) → 8)
    x ← 1
    x) ≡ 8
  bind-shadowing = refl

-- The relation comes from the operation passed as an argument. Comparing
-- its hidden binders directly leaves distinct rigid arguments for the
-- unknown relation. Both checkers elaborate the omitted relation below.
module _ (A : Set) (_∼_ : A → A → Set)
  (trans : {x y z : A} → x ∼ y → y ∼ z → x ∼ z) where

  join : (R : A → A → Set) →
         ({x y z : A} → R x y → R y z → R x z) →
         {x y : A} → Σ A (λ k → Σ (R x k) (λ _ → R k y)) → R x y
  join _ step (_ , left , right) = step left right

  inferred : {x y : A} → Σ A (λ k → Σ (x ∼ k) (λ _ → k ∼ y)) → x ∼ y
  inferred = join _ trans

  same : {x y : A} (p : Σ A (λ k → Σ (x ∼ k) (λ _ → k ∼ y))) →
         inferred p ≡ join _∼_ trans p
  same p = refl

-- Applying a function to explicit arguments consumes a prefix of its
-- telescope: each hidden binder met on the way gets a metavariable, each
-- explicit binder gets the next argument.

data Visibility : Set where
  explicit hidden : Visibility

Telescope : Set
Telescope = List Visibility

map : (ℕ → ℕ) → Maybe ℕ → Maybe ℕ
map f nothing = nothing
map f (just x) = just (f x)

-- The number of binders consumed by n explicit arguments, if there are enough.
consume : Telescope → ℕ → Maybe ℕ
consume Δ zero = just 0
consume [] (suc n) = nothing
consume (explicit ∷ Δ) (suc n) = map suc (consume Δ n)
consume (hidden ∷ Δ) (suc n) = map suc (consume Δ (suc n))

-- The explicit binders among the first k.
explicits : Telescope → ℕ → ℕ
explicits Δ zero = 0
explicits [] (suc k) = 0
explicits (explicit ∷ Δ) (suc k) = suc (explicits Δ k)
explicits (hidden ∷ Δ) (suc k) = explicits Δ k

-- The hidden binders among the first k: the metavariables inserted.
hiddens : Telescope → ℕ → ℕ
hiddens Δ zero = 0
hiddens [] (suc k) = 0
hiddens (explicit ∷ Δ) (suc k) = hiddens Δ k
hiddens (hidden ∷ Δ) (suc k) = suc (hiddens Δ k)

-- Every argument the user wrote fills an explicit binder, and no explicit
-- binder in the consumed prefix is filled by anything else.
consume-explicits : ∀ Δ n k → consume Δ n ≡ just k → explicits Δ k ≡ n
consume-explicits Δ zero .0 refl = refl
consume-explicits (explicit ∷ Δ) (suc n) k p with consume Δ n in rest
consume-explicits (explicit ∷ Δ) (suc n) .(suc j) refl | just j
  rewrite consume-explicits Δ n j rest = refl
consume-explicits (hidden ∷ Δ) (suc n) k p with consume Δ (suc n) in rest
consume-explicits (hidden ∷ Δ) (suc n) .(suc j) refl | just j =
  consume-explicits Δ (suc n) j rest

-- Every consumed slot is accounted for by a written argument or an
-- inserted metavariable.
+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero n = refl
+-suc (suc m) n rewrite +-suc m n = refl

consume-size : ∀ Δ n k → consume Δ n ≡ just k → n + hiddens Δ k ≡ k
consume-size Δ zero .0 refl = refl
consume-size (explicit ∷ Δ) (suc n) k p with consume Δ n in rest
consume-size (explicit ∷ Δ) (suc n) .(suc j) refl | just j
  rewrite consume-size Δ n j rest = refl
consume-size (hidden ∷ Δ) (suc n) k p with consume Δ (suc n) in rest
consume-size (hidden ∷ Δ) (suc n) .(suc j) refl | just j
  rewrite +-suc n (hiddens Δ j) | consume-size Δ (suc n) j rest = refl

-- Too many arguments are an error, not a truncation.
too-many : ∀ n → consume [] (suc n) ≡ nothing
too-many n = refl

module Application where
  open import Agda.Builtin.Nat using (_<_)
  open import Agda.Builtin.Bool using (Bool; true; false)

  arity : Telescope → ℕ
  arity [] = zero
  arity (explicit ∷ Δ) = suc (arity Δ)
  arity (hidden ∷ Δ) = arity Δ

  failed : Maybe ℕ → Bool
  failed nothing = true
  failed (just _) = false

  step : ∀ r → failed (map suc r) ≡ failed r
  step nothing = refl
  step (just _) = refl

  -- This characterization includes telescopes ending in hidden binders.
  overflow : ∀ Δ n → failed (consume Δ n) ≡ (arity Δ < n)
  overflow Δ zero = refl
  overflow [] (suc n) = refl
  overflow (explicit ∷ Δ) (suc n) rewrite step (consume Δ n) = overflow Δ n
  overflow (hidden ∷ Δ) (suc n) rewrite step (consume Δ (suc n)) = overflow Δ (suc n)

  drop : Telescope → ℕ → Telescope
  drop Δ zero = Δ
  drop [] (suc k) = []
  drop (_ ∷ Δ) (suc k) = drop Δ k

  start : ∀ r → r ≡ map (zero +_) r
  start nothing = refl
  start (just _) = refl

  advance : ∀ j r → map suc (map (j +_) r) ≡ map (suc j +_) r
  advance j nothing = refl
  advance j (just _) = refl

  -- Applying arguments in stages consumes the same prefix and fails
  -- on the same excess arguments as applying both lists together.
  in-stages : ∀ Δ n m k → consume Δ n ≡ just k →
    consume Δ (n + m) ≡ map (k +_) (consume (drop Δ k) m)
  in-stages Δ zero m .0 refl = start (consume Δ m)
  in-stages (explicit ∷ Δ) (suc n) m k p with consume Δ n in rest
  in-stages (explicit ∷ Δ) (suc n) m .(suc j) refl | just j
    rewrite in-stages Δ n m j rest = advance j (consume (drop Δ j) m)
  in-stages (hidden ∷ Δ) (suc n) m k p with consume Δ (suc n) in rest
  in-stages (hidden ∷ Δ) (suc n) m .(suc j) refl | just j
    rewrite in-stages Δ (suc n) m j rest = advance j (consume (drop Δ j) m)

-- No argument consumes nothing: trailing hidden binders are left for the
-- expected type to decide.
none : ∀ Δ → consume Δ 0 ≡ just 0
none Δ = refl

_ : consume (hidden ∷ explicit ∷ hidden ∷ explicit ∷ []) 2 ≡ just 4
_ = refl

_ : hiddens (hidden ∷ explicit ∷ hidden ∷ explicit ∷ []) 4 ≡ 2
_ = refl

-- Named arguments, instance arguments, and the types of the inserted
-- metavariables are covered by the executable cases.

-- Decision 0760. After checking an inserted implicit lambda in an
-- irrelevant operand, expose the outer variable only if its application
-- uses the fresh binder. A slot contains a witness exactly when it is
-- in scope and its type converts to the expected dependent function.
module CheckedWitness (A : Set) (B : A → Set) where
  Witness : Set
  Witness = (k : A) → B k

  Slots : Set
  Slots = ℕ → Maybe Witness

  data Argument : Set where
    fresh different unsolved : Argument

  -- Inside the lambda, index zero is the new binder. An outer
  -- variable at index suc i becomes variable i outside the lambda.
  contract : Slots → ℕ → Argument → Maybe ℕ
  contract env zero a = nothing
  contract env (suc i) different = nothing
  contract env (suc i) unsolved = nothing
  contract env (suc i) fresh with env i
  ... | nothing = nothing
  ... | just w = just i

  data Eligible (env : Slots) : ℕ → Argument → ℕ → Set where
    checked : ∀ {i w} → env i ≡ just w → Eligible env (suc i) fresh i

  sound : ∀ env index a i → contract env index a ≡ just i → Eligible env index a i
  sound env zero a i ()
  sound env (suc j) different i ()
  sound env (suc j) unsolved i ()
  sound env (suc j) fresh i eq with env j in found
  sound env (suc j) fresh .j refl | just w = checked found

  complete : ∀ {env index a i} → Eligible env index a i → contract env index a ≡ just i
  complete (checked found) rewrite found = refl

  -- Evaluate the application to the new binder in the extended scope.
  apply-inner : Slots → ℕ → (k : A) → Maybe (B k)
  apply-inner env zero k = nothing
  apply-inner env (suc i) k with env i
  ... | nothing = nothing
  ... | just w = just (w k)

  -- The extracted slot contains one witness that agrees with the body
  -- for every value of the binder, even when its result type varies.
  record Preserved (env : Slots) (index i : ℕ) : Set where
    constructor preserved
    field
      witness : Witness
      outer : env i ≡ just witness
      inner : ∀ k → apply-inner env index k ≡ just (witness k)

  preserve : ∀ env index a i → contract env index a ≡ just i → Preserved env index i
  preserve env index a i eq with sound env index a i eq
  ... | checked {w = w} found = preserved w found body
    where
    body : ∀ k → apply-inner env (suc i) k ≡ just (w k)
    body k rewrite found = refl

-- Type agreement alone cannot justify replacing an arbitrary hidden
-- argument with the bound variable. These functions have the same type
-- and disagree at 1 because only one passes on the hidden argument.
module DifferentArgument where
  P : Set
  P = ∀ {k : ℕ} → ℕ → ℕ

  read : P
  read {k} n = k

  fixed : P
  fixed {k} n = read {0} n

  data Impossible : Set where

  changed : fixed {1} 0 ≡ read {1} 0 → Impossible
  changed ()

-- Exercise implicit insertion itself. In the erased argument of mk
-- the equality domain k ≡ x determines the hidden k. The payload
-- equalities alone then determine equality of the packed values.
module HiddenEvidence (A : Set) where
  P : A → A → Set
  P x y = ∀ {k : A} → k ≡ x → k ≡ y

  data Related : Set where
    mk : (x y : A) → .(P x y) → Related

  left-end : Related → A
  left-end (mk x _ _) = x

  right-end : Related → A
  right-end (mk _ y _) = y

  congruent : ∀ {x y z w} .{p : P x z} .{q : P y w} →
    x ≡ y → z ≡ w → mk x z p ≡ mk y w q
  congruent refl refl = refl

  determined : ∀ r s → left-end r ≡ left-end s → right-end r ≡ right-end s → r ≡ s
  determined (mk x z _) (mk y w _) = congruent

-- Idiom brackets. ⦇ f a₁ … aₙ ⦈ is pure f <*> a₁ <*> … <*> aₙ, for whatever
-- pure and _<*>_ are in scope.

infixl 7 _·_ _⊛_

data Term : Set where
  atom : ℕ → Term
  _·_ : Term → Term → Term
  pure : Term → Term
  _⊛_ : Term → Term → Term

-- The head collects its arguments from the left.
idiom : Term → List Term → Term
idiom h [] = h
idiom h (a ∷ as) = idiom (h ⊛ a) as

bracket : Term → List Term → Term
bracket f as = idiom (pure f) as

apply : Term → List Term → Term
apply h [] = h
apply h (a ∷ as) = apply (h · a) as

-- Read pure as the identity and _⊛_ as application.
erase : Term → Term
erase (atom n) = atom n
erase (f · a) = erase f · erase a
erase (pure t) = erase t
erase (f ⊛ a) = erase f · erase a

erase-all : List Term → List Term
erase-all [] = []
erase-all (a ∷ as) = erase a ∷ erase-all as

erase-idiom : ∀ h as → erase (idiom h as) ≡ apply (erase h) (erase-all as)
erase-idiom h [] = refl
erase-idiom h (a ∷ as) = erase-idiom (h ⊛ a) as

-- In the identity idiom the brackets are plain application: the translation
-- adds nothing but the two operations.
bracket-identity : ∀ f as → erase (bracket f as) ≡ apply (erase f) (erase-all as)
bracket-identity f as = erase-idiom (pure f) as

-- One _⊛_ is used per argument.
stars : Term → ℕ
stars (atom n) = 0
stars (f · a) = 0
stars (pure t) = 0
stars (f ⊛ a) = suc (stars f)

length : List Term → ℕ
length [] = 0
length (a ∷ as) = suc (length as)

stars-idiom : ∀ h as → stars (idiom h as) ≡ length as + stars h
stars-idiom h [] = refl
stars-idiom h (a ∷ as)
  rewrite stars-idiom (h ⊛ a) as | +-suc (length as) (stars h) = refl

+-zero : ∀ n → n + 0 ≡ n
+-zero zero = refl
+-zero (suc n) rewrite +-zero n = refl

stars-bracket : ∀ f as → stars (bracket f as) ≡ length as
stars-bracket f as rewrite stars-idiom (pure f) as = +-zero (length as)

module LiteralOverloading where
  open import Agda.Builtin.Int using (Int; negsuc)
  open import Agda.Builtin.String using (String)
  open import Agda.Builtin.Unit using (⊤; tt)
  open import Agda.Builtin.FromNat using (Number)
  open import Agda.Builtin.FromNeg using (Negative)
  open import Agda.Builtin.FromString using (IsString)

  data Wrapped : Set where
    number : ℕ → Wrapped
    label : String → Wrapped

  negate : ℕ → Int
  negate zero = negsuc zero
  negate (suc n) = negsuc n

  instance
    numbers : Number Wrapped
    numbers = record { Constraint = λ _ → ⊤; fromNat = λ n → number n }

    negatives : Negative Int
    negatives = record { Constraint = λ _ → ⊤; fromNeg = λ n → negate n }

    strings : IsString Wrapped
    strings = record { Constraint = λ _ → ⊤; fromString = λ s → label s }

    trivial : ⊤
    trivial = tt

  -- Positive and string literals use their native types without an
  -- unqualified conversion function. Negative literals use FROMNEG.
  ten : ℕ
  ten = 10

  spelling : String
  spelling = "label"

  negative-proof : -0xA ≡ negsuc 9
  negative-proof = refl

  module Renamed where
    open Agda.Builtin.FromNat using () renaming (fromNat to convert-number)
    open Agda.Builtin.FromString using () renaming (fromString to convert-string)

    number-proof : 0b1010 ≡ number ten
    number-proof = refl

    negative-zero : -0 ≡ number zero
    negative-zero = refl

    string-proof : "label" ≡ label spelling
    string-proof = refl

-- The last operand fixes the map before splitting the equality.
-- The second branch is empty only for a map reflecting zero.
module DeferredAbsurd where
  data Flag : Set where
    z w : Flag

  data Tag (tr : Flag → Flag) : Set where
    tag : Tag tr

  step : {tr : Flag → Flag} →
         ((p : Flag) → tr p ≡ z → p ≡ z) →
         Tag tr → (p : Flag) → tr p ≡ z → p ≡ z
  step f tag p eq = f p eq

  _$_ : {A B : Set} → (A → B) → A → B
  f $ a = f a

  token : Tag (λ p → p)
  token = tag

  reflects = step (λ where z _ → refl; w ()) $ token

  computes : reflects z refl ≡ refl
  computes = refl
