{-# OPTIONS --safe --without-K --no-postfix-projections #-}

module pragmas where

open import Agda.Builtin.Nat using (zero; suc; _+_; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

------------------------------------------------------------------------
-- Options only restrict

-- What a module may contain depends on its options. A stricter option never
-- admits a declaration that the laxer one rejects.
data Declaration : Set where
  definition postulated : Declaration
  declared-primitive : Bool → Declaration
  non-terminating : (body-checked : Bool) → Declaration

admits : (safe : Bool) → Declaration → Bool
admits safe definition = true
admits false postulated = true
admits true postulated = false
admits safe (declared-primitive checked) = checked
admits true (non-terminating _) = false
admits false (non-terminating checked) = checked

safe-admits-less : ∀ d → admits true d ≡ true → admits false d ≡ true
safe-admits-less definition p = refl
safe-admits-less postulated ()
safe-admits-less (declared-primitive checked) p = p
safe-admits-less (non-terminating _) ()

-- A primitive is admitted only with a checked signature, regardless of mode.
primitive-needs-signature : ∀ safe → admits safe (declared-primitive false) ≡ false
primitive-needs-signature safe = refl

non-terminating-needs-body : ∀ safe → admits safe (non-terminating false) ≡ false
non-terminating-needs-body true = refl
non-terminating-needs-body false = refl

-- Ordinary checked definitions remain available under --safe.
definitions-admitted : ∀ safe → admits safe definition ≡ true
definitions-admitted safe = refl

-- Selecting prefix display leaves explicitly written postfix projections
-- available and gives both source forms the same meaning.
record Packed (A : Set) : Set where
  field
    item : A

open Packed using (item)

projection-spellings : ∀ {A} (p : Packed A) → p .item ≡ item p
projection-spellings p = refl

------------------------------------------------------------------------
-- The NATURAL builtin

-- Binding NATURAL makes a literal stand for the numeral of that size, and
-- the arithmetic builtins compute on literals what their clauses compute on
-- numerals.

numeral : ℕ → ℕ
numeral zero = zero
numeral (suc n) = suc (numeral n)

-- A literal is its numeral.
literal : ∀ n → numeral n ≡ n
literal zero = refl
literal (suc n) rewrite literal n = refl

_ : suc (suc (suc zero)) ≡ 3
_ = refl

-- Addition by its clauses agrees with addition on literals.
plus : ℕ → ℕ → ℕ
plus zero n = n
plus (suc m) n = suc (plus m n)

plus-builtin : ∀ m n → plus m n ≡ m + n
plus-builtin zero n = refl
plus-builtin (suc m) n rewrite plus-builtin m n = refl

_ : plus 20 22 ≡ 42
_ = refl

------------------------------------------------------------------------
-- Each builtin is bound once

-- The builtins of a module, including those its imports bring, name
-- definitions. Builtins and definitions are numbered here.
data Binding : Set where
  _↦_ : (builtin target : ℕ) → Binding

data Answer : Set where
  unbound : Answer
  bound : ℕ → Answer

choose : Bool → Answer → Answer → Answer
choose true here later = here
choose false here later = later

lookup : ℕ → List Binding → Answer
lookup builtin [] = unbound
lookup builtin ((other ↦ target) ∷ rest) =
  choose (builtin == other) (bound target) (lookup builtin rest)

-- Binding a builtin that is already bound is refused, as Agda refuses a
-- duplicate binding.
data Outcome : Set where
  refused : Outcome
  extended : List Binding → Outcome

extend : Answer → ℕ → ℕ → List Binding → Outcome
extend unbound builtin target scope =
  extended ((builtin ↦ target) ∷ scope)
extend (bound _) builtin target scope = refused

bind : ℕ → ℕ → List Binding → Outcome
bind builtin target scope =
  extend (lookup builtin scope) builtin target scope

refuses-rebinding : ∀ builtin target scope earlier →
  lookup builtin scope ≡ bound earlier →
  bind builtin target scope ≡ refused
refuses-rebinding builtin target scope earlier p
  rewrite p = refl

-- So a successful binding never changes what an earlier one answers: what
-- was checked against one binding is never used under another.
data Empty : Set where

different : ∀ {answer : Answer} {target} →
  answer ≡ unbound → answer ≡ bound target → Empty
different refl ()

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero zero p = refl
==-sound zero (suc n) ()
==-sound (suc m) zero ()
==-sound (suc m) (suc n) p rewrite ==-sound m n p = refl

unbound-at : ∀ {m n} scope → m ≡ n →
  lookup n scope ≡ unbound → lookup m scope ≡ unbound
unbound-at scope refl p = p

keeps : ∀ same {here later target} →
  (same ≡ true → later ≡ unbound) → later ≡ bound target →
  choose same here later ≡ bound target
keeps false fresh old = old
keeps true fresh old with different (fresh refl) old
... | ()

binding-keeps-answers : ∀ builtin target scope other earlier →
  lookup builtin scope ≡ unbound →
  lookup other scope ≡ bound earlier →
  lookup other ((builtin ↦ target) ∷ scope) ≡ bound earlier
binding-keeps-answers builtin target scope other earlier fresh old =
  keeps (other == builtin)
    (λ same → unbound-at scope (==-sound other builtin same) fresh) old

-- Pragmas that change what is checked, such as TERMINATING, are rejected by
-- the implementation; that is covered by the executable cases.

------------------------------------------------------------------------
-- Builtin datatype shapes

-- `bind_builtin` in `pragmas.ml` checks a datatype bound to NATURAL, BOOL,
-- LIST, or MAYBE in the same way. The datatype must not be a record and
-- must have exactly two constructors. They are ordered by their numbers of
-- fields, keeping the declared order on a tie, and the first gets the first
-- role. The datatype's own type and each constructor's fields must then
-- have the role's shape. UNIT needs a record in Set with no fields.
--
-- The model abstracts a datatype to its own type (`Former`) and the fields
-- of each constructor (`Field`): the datatype itself, the element type of a
-- container, or another type. `two` decides a two-role builtin as
-- `pragmas.ml` does. `Fills` states Agda's rule without an order: the
-- constructors fill the two roles, as declared or swapped. The section
-- proves:
--
-- * `two-sound`: an accepted datatype fills the roles in the order given.
-- * `two-complete`: when the first role has fewer fields than the second,
--   as for NATURAL, LIST, and MAYBE, every datatype that fills the roles in
--   either order is accepted with that order. So the declared order of the
--   constructors never changes the verdict or the roles.
-- * `two-complete-declared`: BOOL, whose roles have equal shapes, is
--   accepted in the declared order; TRUE and FALSE are then bound by name.
-- * Examples: the shapes of Agda.Builtin and of the owned fixtures that
--   Agda accepts are accepted, and the shapes of the owned fixtures that
--   Agda rejects for their shape are rejected.
--
-- The model does not represent type conversion, levels beyond the three
-- datatype formers, EQUALITY, INTEGER, the primitive types, or bindings
-- that are not datatypes. It is a specification of the shape rule, not a
-- proof about `pragmas.ml`; the executable cases are in `pragmas_test.ml`
-- and the owned fixtures.
module Shapes where
  open import Agda.Builtin.Nat using (_<_)

  data Field : Set where
    self element other : Field

  -- D : Set without parameters or indices; D {a} (A : Set a) : Set a;
  -- D (A : Set) : Set; anything else, such as D : Set₁.
  data Former : Set where
    closed polymorphic simple larger : Former

  record Shape : Set where
    constructor shape
    field
      is-record : Bool
      former : Former
      constructors : List (List Field)

  infixr 4 _,_

  record Roles : Set where
    constructor _,_
    field
      first second : List Field

  data Order : Set where
    in-order swapped : Order

  data Verdict : Set where
    rejected : Verdict
    accepted : Order → Verdict

  length : List Field → ℕ
  length [] = zero
  length (_ ∷ fields) = suc (length fields)

  -- A stable sort of two constructors by their numbers of fields.
  order : Bool → Order
  order true = swapped
  order false = in-order

  arrange : List Field → List Field → Order
  arrange c₁ c₂ = order (length c₂ < length c₁)

  ordered : Order → List Field → List Field → Roles
  ordered in-order c₁ c₂ = c₁ , c₂
  ordered swapped c₁ c₂ = c₂ , c₁

  infixr 6 _&&_

  _&&_ : Bool → Bool → Bool
  true && b = b
  false && _ = false

  same-field : Field → Field → Bool
  same-field self self = true
  same-field element element = true
  same-field other other = true
  same-field _ _ = false

  same : List Field → List Field → Bool
  same [] [] = true
  same (x ∷ xs) (y ∷ ys) = same-field x y && same xs ys
  same _ _ = false

  matches : Roles → Roles → Bool
  matches (a , b) (c , d) = same a c && same b d

  accept-if : Bool → Order → Verdict
  accept-if true o = accepted o
  accept-if false _ = rejected

  two : (Former → Bool) → Roles → Shape → Verdict
  two fits roles (shape true _ _) = rejected
  two fits roles (shape false f []) = rejected
  two fits roles (shape false f (_ ∷ [])) = rejected
  two fits roles (shape false f (c₁ ∷ c₂ ∷ [])) =
    accept-if (fits f && matches (ordered (arrange c₁ c₂) c₁ c₂) roles)
      (arrange c₁ c₂)
  two fits roles (shape false f (_ ∷ _ ∷ _ ∷ _)) = rejected

  is-closed : Former → Bool
  is-closed closed = true
  is-closed _ = false

  container : Former → Bool
  container polymorphic = true
  container simple = true
  container _ = false

  natural? bool? list? maybe? : Shape → Verdict
  natural? = two is-closed ([] , self ∷ [])
  bool? = two is-closed ([] , [])
  list? = two container ([] , element ∷ self ∷ [])
  maybe? = two container ([] , element ∷ [])

  unit? : Shape → Bool
  unit? (shape true closed ([] ∷ [])) = true
  unit? _ = false

  -- Agda's rule: the two constructors fill the two roles, in some order.
  data Fills (fits : Former → Bool) (roles : Roles) : Shape → Order → Set where
    as-declared : ∀ {f} → fits f ≡ true →
      Fills fits roles
        (shape false f (Roles.first roles ∷ Roles.second roles ∷ [])) in-order
    as-swapped : ∀ {f} → fits f ≡ true →
      Fills fits roles
        (shape false f (Roles.second roles ∷ Roles.first roles ∷ [])) swapped

  &&-left : ∀ {a b} → (a && b) ≡ true → a ≡ true
  &&-left {true} _ = refl
  &&-left {false} ()

  &&-right : ∀ {a b} → (a && b) ≡ true → b ≡ true
  &&-right {true} p = p
  &&-right {false} ()

  &&-intro : ∀ {a b} → a ≡ true → b ≡ true → (a && b) ≡ true
  &&-intro refl refl = refl

  same-field-sound : ∀ x y → same-field x y ≡ true → x ≡ y
  same-field-sound self self _ = refl
  same-field-sound self element ()
  same-field-sound self other ()
  same-field-sound element self ()
  same-field-sound element element _ = refl
  same-field-sound element other ()
  same-field-sound other self ()
  same-field-sound other element ()
  same-field-sound other other _ = refl

  same-field-refl : ∀ x → same-field x x ≡ true
  same-field-refl self = refl
  same-field-refl element = refl
  same-field-refl other = refl

  cons-≡ : ∀ {x y : Field} {xs ys} → x ≡ y → xs ≡ ys → (x ∷ xs) ≡ (y ∷ ys)
  cons-≡ refl refl = refl

  same-sound : ∀ xs ys → same xs ys ≡ true → xs ≡ ys
  same-sound [] [] _ = refl
  same-sound [] (_ ∷ _) ()
  same-sound (_ ∷ _) [] ()
  same-sound (x ∷ xs) (y ∷ ys) p =
    cons-≡ (same-field-sound x y (&&-left p))
      (same-sound xs ys (&&-right {same-field x y} p))

  same-refl : ∀ xs → same xs xs ≡ true
  same-refl [] = refl
  same-refl (x ∷ xs) = &&-intro (same-field-refl x) (same-refl xs)

  accept-inv : ∀ b o {o′} → accept-if b o ≡ accepted o′ → b ≡ true
  accept-inv true _ _ = refl
  accept-inv false _ ()

  accept-order : ∀ b o {o′} → accept-if b o ≡ accepted o′ → o ≡ o′
  accept-order true _ refl = refl
  accept-order false _ ()

  declared : ∀ {fits roles f c₁ c₂} → fits f ≡ true →
    c₁ ≡ Roles.first roles → c₂ ≡ Roles.second roles →
    Fills fits roles (shape false f (c₁ ∷ c₂ ∷ [])) in-order
  declared p refl refl = as-declared p

  swapped-fills : ∀ {fits roles f c₁ c₂} → fits f ≡ true →
    c₂ ≡ Roles.first roles → c₁ ≡ Roles.second roles →
    Fills fits roles (shape false f (c₁ ∷ c₂ ∷ [])) swapped
  swapped-fills p refl refl = as-swapped p

  fills-at : ∀ {fits roles o′} f c₁ c₂ o →
    o ≡ o′ →
    (fits f && matches (ordered o c₁ c₂) roles) ≡ true →
    Fills fits roles (shape false f (c₁ ∷ c₂ ∷ [])) o′
  fills-at {fits} {a , b} f c₁ c₂ in-order refl p =
    declared (&&-left p)
      (same-sound c₁ a (&&-left (&&-right {fits f} p)))
      (same-sound c₂ b (&&-right {same c₁ a} (&&-right {fits f} p)))
  fills-at {fits} {a , b} f c₁ c₂ swapped refl p =
    swapped-fills (&&-left p)
      (same-sound c₂ a (&&-left (&&-right {fits f} p)))
      (same-sound c₁ b (&&-right {same c₂ a} (&&-right {fits f} p)))

  -- An accepted datatype fills the roles in the order the check gives.
  two-sound : ∀ fits roles s o → two fits roles s ≡ accepted o → Fills fits roles s o
  two-sound fits roles (shape true _ _) o ()
  two-sound fits roles (shape false f []) o ()
  two-sound fits roles (shape false f (_ ∷ [])) o ()
  two-sound fits roles (shape false f (c₁ ∷ c₂ ∷ [])) o p =
    fills-at f c₁ c₂ (arrange c₁ c₂)
      (accept-order (fits f && matches (ordered (arrange c₁ c₂) c₁ c₂) roles)
        (arrange c₁ c₂) p)
      (accept-inv (fits f && matches (ordered (arrange c₁ c₂) c₁ c₂) roles)
        (arrange c₁ c₂) p)
  two-sound fits roles (shape false f (_ ∷ _ ∷ _ ∷ _)) o ()

  <-asym : ∀ m n → (m < n) ≡ true → (n < m) ≡ false
  <-asym zero zero ()
  <-asym zero (suc n) _ = refl
  <-asym (suc m) zero ()
  <-asym (suc m) (suc n) p = <-asym m n p

  matches-refl : ∀ roles → matches roles roles ≡ true
  matches-refl (a , b) = &&-intro (same-refl a) (same-refl b)

  accepted-at : ∀ fits {roles} f c₁ c₂ o → arrange c₁ c₂ ≡ o →
    fits f ≡ true → ordered o c₁ c₂ ≡ roles →
    two fits roles (shape false f (c₁ ∷ c₂ ∷ [])) ≡ accepted o
  accepted-at fits f c₁ c₂ o refl p refl
    rewrite p | matches-refl (ordered (arrange c₁ c₂) c₁ c₂) = refl

  order-false : ∀ {b} → b ≡ false → order b ≡ in-order
  order-false refl = refl

  order-true : ∀ {b} → b ≡ true → order b ≡ swapped
  order-true refl = refl

  -- When the first role has fewer fields, either declared order is
  -- accepted, with the roles where the constructors are.
  two-complete : ∀ fits roles →
    (length (Roles.first roles) < length (Roles.second roles)) ≡ true →
    ∀ s o → Fills fits roles s o → two fits roles s ≡ accepted o
  two-complete fits (a , b) fewer _ _ (as-declared {f} p) =
    accepted-at fits f a b in-order
      (order-false (<-asym (length a) (length b) fewer)) p refl
  two-complete fits (a , b) fewer _ _ (as-swapped {f} p) =
    accepted-at fits f b a swapped (order-true fewer) p refl

  ≮-refl : ∀ n → (n < n) ≡ false
  ≮-refl zero = refl
  ≮-refl (suc n) = ≮-refl n

  -- With equal role shapes, as for BOOL, the declared order is kept.
  two-complete-declared : ∀ fits a f → fits f ≡ true →
    two fits (a , a) (shape false f (a ∷ a ∷ [])) ≡ accepted in-order
  two-complete-declared fits a f p =
    accepted-at fits f a a in-order (order-false (≮-refl (length a))) p refl

  -- So NATURAL, LIST, and MAYBE accept exactly the datatypes that fill
  -- their roles in some order.
  natural-complete : ∀ s o → Fills is-closed ([] , self ∷ []) s o → natural? s ≡ accepted o
  natural-complete = two-complete is-closed ([] , self ∷ []) refl

  list-complete : ∀ s o → Fills container ([] , element ∷ self ∷ []) s o → list? s ≡ accepted o
  list-complete = two-complete container ([] , element ∷ self ∷ []) refl

  maybe-complete : ∀ s o → Fills container ([] , element ∷ []) s o → maybe? s ≡ accepted o
  maybe-complete = two-complete container ([] , element ∷ []) refl

  -- Agda.Builtin.Nat, and `own_natural`, which declares `s` before `z`.
  _ : natural? (shape false closed ([] ∷ (self ∷ []) ∷ [])) ≡ accepted in-order
  _ = refl

  _ : natural? (shape false closed ((self ∷ []) ∷ [] ∷ [])) ≡ accepted swapped
  _ = refl

  -- `large_natural`: N : Set₁.
  _ : natural? (shape false larger ([] ∷ (self ∷ []) ∷ [])) ≡ rejected
  _ = refl

  -- Two constant constructors are a BOOL, not a NATURAL.
  _ : natural? (shape false closed ([] ∷ [] ∷ [])) ≡ rejected
  _ = refl

  _ : bool? (shape false closed ([] ∷ [] ∷ [])) ≡ accepted in-order
  _ = refl

  -- A successor is not a BOOL constructor.
  _ : bool? (shape false closed ([] ∷ (self ∷ []) ∷ [])) ≡ rejected
  _ = refl

  -- Agda.Builtin.List, and List (A : Set) : Set with cons first.
  _ : list? (shape false polymorphic ([] ∷ (element ∷ self ∷ []) ∷ [])) ≡ accepted in-order
  _ = refl

  _ : list? (shape false simple ((element ∷ self ∷ []) ∷ [] ∷ [])) ≡ accepted swapped
  _ = refl

  -- `list_without_tail`: cons : A → A → L A.
  _ : list? (shape false simple ([] ∷ (element ∷ element ∷ []) ∷ [])) ≡ rejected
  _ = refl

  -- `single_list`: only nil.
  _ : list? (shape false simple ([] ∷ [])) ≡ rejected
  _ = refl

  -- Agda.Builtin.Maybe; a Maybe whose just holds the datatype itself.
  _ : maybe? (shape false polymorphic ([] ∷ (element ∷ []) ∷ [])) ≡ accepted in-order
  _ = refl

  _ : maybe? (shape false polymorphic ([] ∷ (self ∷ []) ∷ [])) ≡ rejected
  _ = refl

  -- Agda.Builtin.Unit, and `unit_datatype`, a datatype instead of a record.
  _ : unit? (shape true closed ([] ∷ [])) ≡ true
  _ = refl

  _ : unit? (shape false closed ([] ∷ [])) ≡ false
  _ = refl

------------------------------------------------------------------------
-- Resolving reflected constructor roles

-- A closed role such as PRECRELATED names a parent datatype and an ordered
-- list of fields. Numbers here stand for global ids and for equivalence
-- classes of checked field types including binder modes. The proof covers
-- selection after scope lookup, assuming conversion supplies these classes.
module Reflection where
  open Shapes using (_&&_; &&-left; &&-right)

  data Signature : Set where
    signature : (id : ℕ) → List ℕ → Signature

  data Candidate : Set where
    of-parent : ℕ → Signature → Candidate

  -- Resolve overloading by parent alone, before inspecting the fields.
  select : ℕ → List Candidate → List Signature
  select p [] = []
  select p (of-parent q s ∷ cs) with p == q
  ... | true = s ∷ select p cs
  ... | false = select p cs

  exact : List ℕ → List ℕ → Bool
  exact [] [] = true
  exact (x ∷ xs) (y ∷ ys) = (x == y) && exact xs ys
  exact _ _ = false

  inspect : List ℕ → List Signature → Answer
  inspect wanted (signature id fields ∷ []) =
    choose (exact fields wanted) (bound id) unbound
  inspect _ _ = unbound

  resolve : ℕ → List ℕ → List Candidate → Answer
  resolve p wanted cs = inspect wanted (select p cs)

  -- Exactly one occurrence of the parent, with the given id and fields.
  -- Candidates on either side may have any signature.
  data Absent (p : ℕ) : List Candidate → Set where
    end : Absent p []
    skip : ∀ {q s cs} → (p == q) ≡ false → Absent p cs →
      Absent p (of-parent q s ∷ cs)

  data Unique (p : ℕ) (s : Signature) : List Candidate → Set where
    here : ∀ {cs} → Absent p cs → Unique p s (of-parent p s ∷ cs)
    later : ∀ {q t cs} → (p == q) ≡ false → Unique p s cs →
      Unique p s (of-parent q t ∷ cs)

  exact-sound : ∀ xs ys → exact xs ys ≡ true → xs ≡ ys
  exact-sound [] [] _ = refl
  exact-sound [] (_ ∷ _) ()
  exact-sound (_ ∷ _) [] ()
  exact-sound (x ∷ xs) (y ∷ ys) eq
    rewrite ==-sound x y (&&-left eq) | exact-sound xs ys (&&-right {x == y} eq) = refl

  inspect-sound : ∀ wanted ss id → inspect wanted ss ≡ bound id →
    ss ≡ signature id wanted ∷ []
  inspect-sound wanted [] id ()
  inspect-sound wanted (signature j fs ∷ []) id eq with exact fs wanted in matches
  ... | true with eq
  ...   | refl rewrite exact-sound fs wanted matches = refl
  inspect-sound wanted (signature j fs ∷ []) id () | false
  inspect-sound wanted (signature j fs ∷ _ ∷ _) id ()

  absent : ∀ p cs → select p cs ≡ [] → Absent p cs
  absent p [] _ = end
  absent p (of-parent q t ∷ cs) eq with p == q in same
  ... | false = skip same (absent p cs eq)
  absent p (of-parent q t ∷ cs) () | true

  singleton : ∀ p cs s → select p cs ≡ s ∷ [] → Unique p s cs
  singleton p [] s ()
  singleton p (of-parent q t ∷ cs) s eq with p == q in same
  ... | false = later same (singleton p cs s eq)
  ... | true with select p cs in rest
  singleton p (of-parent q t ∷ cs) .t refl | true | []
    rewrite ==-sound p q same = here (absent q cs rest)
  singleton p (of-parent q t ∷ cs) s () | true | _ ∷ _

  resolve-sound : ∀ p wanted cs id → resolve p wanted cs ≡ bound id →
    Unique p (signature id wanted) cs
  resolve-sound p wanted cs id eq =
    singleton p cs (signature id wanted) (inspect-sound wanted (select p cs) id eq)

  ==-refl : ∀ n → (n == n) ≡ true
  ==-refl zero = refl
  ==-refl (suc n) = ==-refl n

  exact-refl : ∀ xs → exact xs xs ≡ true
  exact-refl [] = refl
  exact-refl (x ∷ xs) rewrite ==-refl x = exact-refl xs

  select-none : ∀ {p cs} → Absent p cs → select p cs ≡ []
  select-none end = refl
  select-none (skip other rest) rewrite other = select-none rest

  select-one : ∀ {p s cs} → Unique p s cs → select p cs ≡ s ∷ []
  select-one {p} (here rest) rewrite ==-refl p | select-none rest = refl
  select-one (later other rest) rewrite other = select-one rest

  resolve-complete : ∀ {p wanted cs id} → Unique p (signature id wanted) cs →
    resolve p wanted cs ≡ bound id
  resolve-complete {wanted = wanted} unique
    rewrite select-one unique | exact-refl wanted = refl

  -- PRECRELATED and AGDALITFLOAT both take a Float. Only the parent
  -- distinguishes them. A second constructor of that parent remains
  -- ambiguous even if its fields differ.
  related float-literal unrelated : Candidate
  related = of-parent 1 (signature 10 (3 ∷ []))
  float-literal = of-parent 2 (signature 11 (3 ∷ []))
  unrelated = of-parent 1 (signature 12 [])

  _ : resolve 1 (3 ∷ []) (float-literal ∷ related ∷ []) ≡ bound 10
  _ = refl

  _ : resolve 1 (3 ∷ []) (related ∷ unrelated ∷ []) ≡ unbound
  _ = refl

  _ : resolve 1 [] (float-literal ∷ related ∷ []) ≡ unbound
  _ = refl
