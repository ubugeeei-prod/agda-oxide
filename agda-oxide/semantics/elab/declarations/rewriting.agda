{-# OPTIONS --safe --without-K #-}

module rewriting where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Unit using (⊤; tt)

------------------------------------------------------------------------
-- Rewrite rules preserve types

-- A model of rewriting by REWRITE rules over first-order terms. Agda checks
-- a rule `q : Γ → lhs ≡ rhs` once, when the pragma adds it, and afterwards
-- rewrites any term that is an instance of `lhs` without checking types
-- again. This module states the conditions of the check that make every
-- such step type-preserving, and shows that each is needed.
--
-- Covered: the left-hand side has a symbol at its head, every variable of
-- the rule's telescope occurs in the left-hand side, both sides have the
-- rule's type, a step may rewrite any subterm, and matching a linear
-- left-hand side finds an instance. Omitted: dependent types (the model is
-- many-sorted), binders, eta, matching a non-linear left-hand side by
-- conversion, confluence, termination, and the check that the left-hand
-- side does not reduce.

data ⊥ : Set where

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

¬_ : Set → Set
¬ A = A → ⊥

data Fin : ℕ → Set where
  zero : ∀ {n} → Fin (suc n)
  suc : ∀ {n} → Fin n → Fin (suc n)

-- Sorts and symbols are numbered.
Ty : Set
Ty = ℕ

Sym : Set
Sym = ℕ

module Signature (arguments : Sym → List Ty) (result : Sym → Ty) where

  data Term (n : ℕ) : Set
  data Terms (n : ℕ) : Set

  data Term n where
    var : Fin n → Term n
    app : Sym → Terms n → Term n

  data Terms n where
    ε : Terms n
    _◂_ : Term n → Terms n → Terms n

  infixr 5 _◂_

  Ctx : ℕ → Set
  Ctx n = Fin n → Ty

  infix 3 _⊢_∶_ _⊢*_∶_

  data _⊢_∶_ {n} (Γ : Ctx n) : Term n → Ty → Set
  data _⊢*_∶_ {n} (Γ : Ctx n) : Terms n → List Ty → Set

  data _⊢_∶_ {n} Γ where
    var : ∀ x → Γ ⊢ var x ∶ Γ x
    -- The sort is an equation, so that matching on a typing never has to
    -- unify two applications of `result` (no K).
    app : ∀ {f ts A} → result f ≡ A → Γ ⊢* ts ∶ arguments f → Γ ⊢ app f ts ∶ A

  data _⊢*_∶_ {n} Γ where
    ε : Γ ⊢* ε ∶ []
    _◂_ : ∀ {t ts A As} → Γ ⊢ t ∶ A → Γ ⊢* ts ∶ As → Γ ⊢* t ◂ ts ∶ A ∷ As

  Subst : ℕ → ℕ → Set
  Subst m n = Fin m → Term n

  sub : ∀ {m n} → Subst m n → Term m → Term n
  subs : ∀ {m n} → Subst m n → Terms m → Terms n
  sub σ (var x) = σ x
  sub σ (app f ts) = app f (subs σ ts)
  subs σ ε = ε
  subs σ (t ◂ ts) = sub σ t ◂ subs σ ts

  -- A substitution that gives each variable a term of its sort.
  _⊢ˢ_∶_ : ∀ {m n} → Ctx n → Subst m n → Ctx m → Set
  Δ ⊢ˢ σ ∶ Γ = ∀ x → Δ ⊢ σ x ∶ Γ x

  substitution : ∀ {m n} {Γ : Ctx m} {Δ : Ctx n} {σ t A} →
    Δ ⊢ˢ σ ∶ Γ → Γ ⊢ t ∶ A → Δ ⊢ sub σ t ∶ A
  substitution* : ∀ {m n} {Γ : Ctx m} {Δ : Ctx n} {σ ts As} →
    Δ ⊢ˢ σ ∶ Γ → Γ ⊢* ts ∶ As → Δ ⊢* subs σ ts ∶ As
  substitution typed (var x) = typed x
  substitution typed (app eq ts) = app eq (substitution* typed ts)
  substitution* typed ε = ε
  substitution* typed (t ◂ ts) = substitution typed t ◂ substitution* typed ts

  -- Where a variable occurs.
  infix 4 _∈_ _∈*_

  data _∈_ {n} (x : Fin n) : Term n → Set
  data _∈*_ {n} (x : Fin n) : Terms n → Set

  data _∈_ {n} x where
    here : x ∈ var x
    argument : ∀ {f ts} → x ∈* ts → x ∈ app f ts

  data _∈*_ {n} x where
    first : ∀ {t ts} → x ∈ t → x ∈* t ◂ ts
    later : ∀ {t ts} → x ∈* ts → x ∈* t ◂ ts

  -- An instance of a term at the same sort gives every variable that occurs
  -- in the term a value of the variable's sort: below a symbol, the
  -- signature fixes the sort of each argument.
  occurrence : ∀ {m n} {Γ : Ctx m} {Δ : Ctx n} {σ t A x} →
    Γ ⊢ t ∶ A → Δ ⊢ sub σ t ∶ A → x ∈ t → Δ ⊢ σ x ∶ Γ x
  occurrence* : ∀ {m n} {Γ : Ctx m} {Δ : Ctx n} {σ ts As x} →
    Γ ⊢* ts ∶ As → Δ ⊢* subs σ ts ∶ As → x ∈* ts → Δ ⊢ σ x ∶ Γ x
  occurrence (var x) matched here = matched
  occurrence (app _ ts) (app _ matches) (argument x∈) =
    occurrence* ts matches x∈
  occurrence* (t ◂ ts) (matched ◂ matches) (first x∈) =
    occurrence t matched x∈
  occurrence* (t ◂ ts) (matched ◂ matches) (later x∈) =
    occurrence* ts matches x∈

  ----------------------------------------------------------------------
  -- Rules and the conditions of the check

  -- The left-hand side is a symbol applied to arguments: rules are found by
  -- the head of a stuck application, never by a bare variable.
  record Rule : Set where
    constructor rule
    field
      size : ℕ
      context : Ctx size
      head : Sym
      patterns : Terms size
      rhs : Term size

    lhs : Term size
    lhs = app head patterns

  open Rule using (size; context; head; rhs; lhs)

  -- What adding the rule checks. The rule's type `lhs ≡ rhs` is well formed,
  -- so both sides have its sort, and every variable of the telescope occurs
  -- in the left-hand side (Agda's RewriteVariablesNotBoundByLHS).
  record Legal (r : Rule) : Set where
    constructor legal
    field
      lhs-typed : context r ⊢ lhs r ∶ result (head r)
      rhs-typed : context r ⊢ rhs r ∶ result (head r)
      bound : ∀ x → x ∈ lhs r

  open Legal using (lhs-typed; rhs-typed; bound)

  -- One rewrite step at any position, by a rule that was admitted.
  infix 4 _⟶_ _⟶*_

  data _⟶_ {n} : Term n → Term n → Set
  data _⟶*_ {n} : Terms n → Terms n → Set

  data _⟶_ {n} where
    rewrite-by : ∀ r → Legal r → (σ : Subst (size r) n) →
      sub σ (lhs r) ⟶ sub σ (rhs r)
    inside : ∀ {f ts us} → ts ⟶* us → app f ts ⟶ app f us

  data _⟶*_ {n} where
    first : ∀ {t u ts} → t ⟶ u → t ◂ ts ⟶* u ◂ ts
    later : ∀ {t ts us} → ts ⟶* us → t ◂ ts ⟶* t ◂ us

  -- An instance of the left-hand side has the rule's sort, and so does the
  -- same instance of the right-hand side.
  instance-preserved : ∀ r → Legal r → ∀ {n} {Δ : Ctx n} (σ : Subst (size r) n) {A} →
    Δ ⊢ sub σ (lhs r) ∶ A → Δ ⊢ sub σ (rhs r) ∶ A
  instance-preserved r ok σ (app refl matches) =
    substitution typed (rhs-typed ok)
    where
    typed : _ ⊢ˢ σ ∶ context r
    typed x = occurrence (lhs-typed ok) (app refl matches) (bound ok x)

  -- Subject reduction: a step by admitted rules, anywhere in a term, keeps
  -- the term's sort.
  preserve : ∀ {n} {Δ : Ctx n} {t u A} → t ⟶ u → Δ ⊢ t ∶ A → Δ ⊢ u ∶ A
  preserve* : ∀ {n} {Δ : Ctx n} {ts us As} → ts ⟶* us → Δ ⊢* ts ∶ As → Δ ⊢* us ∶ As
  preserve (rewrite-by r ok σ) typed = instance-preserved r ok σ typed
  preserve (inside step) (app eq typed) = app eq (preserve* step typed)
  preserve* (first step) (t ◂ ts) = preserve step t ◂ ts
  preserve* (later step) (t ◂ ts) = t ◂ preserve* step ts

  ----------------------------------------------------------------------
  -- Matching a linear left-hand side

  -- Linear first-order left-hand sides use each variable once. Matching
  -- these patterns combines the argument bindings without comparing their
  -- terms.

  _≟_ : ∀ {n} → Fin n → Fin n → Bool
  zero ≟ zero = true
  zero ≟ suc _ = false
  suc _ ≟ zero = false
  suc x ≟ suc y = x ≟ y

  ≟-refl : ∀ {n} (x : Fin n) → (x ≟ x) ≡ true
  ≟-refl zero = refl
  ≟-refl (suc x) = ≟-refl x

  ≟-sound : ∀ {n} (x y : Fin n) → (x ≟ y) ≡ true → x ≡ y
  ≟-sound zero zero eq = refl
  ≟-sound zero (suc y) ()
  ≟-sound (suc x) zero ()
  ≟-sound (suc x) (suc y) eq with ≟-sound x y eq
  ... | refl = refl

  ==-sound : ∀ a b → (a == b) ≡ true → a ≡ b
  ==-sound zero zero eq = refl
  ==-sound zero (suc b) ()
  ==-sound (suc a) zero ()
  ==-sound (suc a) (suc b) eq with ==-sound a b eq
  ... | refl = refl

  -- Bindings found so far.
  Partial : ℕ → ℕ → Set
  Partial m n = Fin m → Maybe (Term n)

  single : ∀ {m n} → Fin m → Term n → Partial m n
  single x t y with x ≟ y
  ... | true = just t
  ... | false = nothing

  none : ∀ {m n} → Partial m n
  none _ = nothing

  union : ∀ {m n} → Partial m n → Partial m n → Partial m n
  union ρ ρ′ x with ρ x
  ... | just t = just t
  ... | nothing = ρ′ x

  match : ∀ {m n} → Term m → Term n → Maybe (Partial m n)
  match* : ∀ {m n} → Terms m → Terms n → Maybe (Partial m n)
  match (var x) t = just (single x t)
  match (app f ps) (var _) = nothing
  match (app f ps) (app g ts) with f == g
  ... | true = match* ps ts
  ... | false = nothing
  match* ε ε = just none
  match* ε (_ ◂ _) = nothing
  match* (_ ◂ _) ε = nothing
  match* (p ◂ ps) (t ◂ ts) with match p t | match* ps ts
  ... | just ρ | just ρ′ = just (union ρ ρ′)
  ... | just _ | nothing = nothing
  ... | nothing | _ = nothing

  -- Matching binds only variables of the pattern.
  bound-occur : ∀ {m n} (p : Term m) (t : Term n) {ρ x u} →
    match p t ≡ just ρ → ρ x ≡ just u → x ∈ p
  bound-occur* : ∀ {m n} (ps : Terms m) (ts : Terms n) {ρ x u} →
    match* ps ts ≡ just ρ → ρ x ≡ just u → x ∈* ps
  bound-occur (var y) t {x = x} refl found with y ≟ x in same
  ... | true with ≟-sound y x same
  ...   | refl = here
  bound-occur (var y) t {x = x} refl () | false
  bound-occur (app f ps) (var _) ()
  bound-occur (app f ps) (app g ts) eq found with f == g
  ... | true = argument (bound-occur* ps ts eq found)
  bound-occur (app f ps) (app g ts) () found | false
  bound-occur* ε ε refl ()
  bound-occur* ε (_ ◂ _) ()
  bound-occur* (_ ◂ _) ε ()
  bound-occur* (p ◂ ps) (t ◂ ts) {x = x} eq found
    with match p t in left | match* ps ts in right
  bound-occur* (p ◂ ps) (t ◂ ts) {x = x} refl found | just ρ | just ρ′
    with ρ x in here′
  ... | just _ = first (bound-occur p t left here′)
  ... | nothing = later (bound-occur* ps ts right found)
  bound-occur* (p ◂ ps) (t ◂ ts) () found | just _ | nothing
  bound-occur* (p ◂ ps) (t ◂ ts) () found | nothing | _

  -- Linear: no variable occurs twice.
  Linear : ∀ {m} → Term m → Set
  Linear* : ∀ {m} → Terms m → Set
  Linear (var x) = ⊤
  Linear (app f ps) = Linear* ps
  Linear* ε = ⊤
  Linear* (p ◂ ps) =
    Linear p × (Linear* ps × (∀ x → x ∈ p → x ∈* ps → ⊥))

  nothing≢just : ∀ {A : Set} {n} {u : Term n} → nothing ≡ just u → A
  nothing≢just ()

  -- A total substitution agrees with the bindings.
  Extends : ∀ {m n} → Subst m n → Partial m n → Set
  Extends σ ρ = ∀ x {u} → ρ x ≡ just u → σ x ≡ u

  extends-left : ∀ {m n} {σ : Subst m n} ρ ρ′ →
    Extends σ (union ρ ρ′) → Extends σ ρ
  extends-left ρ ρ′ ext x found = ext x (lemma found)
    where
    lemma : ∀ {u} → ρ x ≡ just u → union ρ ρ′ x ≡ just u
    lemma eq with ρ x
    ... | just _ = eq
    ... | nothing = nothing≢just eq

  extends-right : ∀ {m n} {σ : Subst m n} ρ ρ′ →
    (∀ x {u v} → ρ x ≡ just u → ρ′ x ≡ just v → ⊥) →
    Extends σ (union ρ ρ′) → Extends σ ρ′
  extends-right ρ ρ′ apart ext x {u} found = ext x lemma
    where
    lemma : union ρ ρ′ x ≡ just u
    lemma with ρ x in left
    ... | just _ = ⊥-elim (apart x left found)
      where
      ⊥-elim : ∀ {A : Set} → ⊥ → A
      ⊥-elim ()
    ... | nothing = found

  cong-app : ∀ {n} f {ts us : Terms n} → ts ≡ us → app f ts ≡ app f us
  cong-app f refl = refl

  cong-◂ : ∀ {n} {t u : Term n} {ts us} → t ≡ u → ts ≡ us → t ◂ ts ≡ u ◂ us
  cong-◂ refl refl = refl

  -- What matching a linear pattern finds is an instance: any substitution
  -- that agrees with the bindings turns the pattern into the term.
  match-sound : ∀ {m n} (p : Term m) (t : Term n) {ρ} {σ : Subst m n} →
    Linear p → match p t ≡ just ρ → Extends σ ρ → sub σ p ≡ t
  match-sound* : ∀ {m n} (ps : Terms m) (ts : Terms n) {ρ} {σ : Subst m n} →
    Linear* ps → match* ps ts ≡ just ρ → Extends σ ρ → subs σ ps ≡ ts
  match-sound (var x) t linear refl ext = ext x lemma
    where
    lemma : single x t x ≡ just t
    lemma rewrite ≟-refl x = refl
  match-sound (app f ps) (var _) linear () ext
  match-sound (app f ps) (app g ts) linear eq ext with f == g in same
  ... | true with ==-sound f g same
  ...   | refl = cong-app f (match-sound* ps ts linear eq ext)
  match-sound (app f ps) (app g ts) linear () ext | false
  match-sound* ε ε linear refl ext = refl
  match-sound* ε (_ ◂ _) linear () ext
  match-sound* (_ ◂ _) ε linear () ext
  match-sound* (p ◂ ps) (t ◂ ts) (lp , (lps , apart)) eq ext
    with match p t in left | match* ps ts in right
  match-sound* (p ◂ ps) (t ◂ ts) (lp , (lps , apart)) refl ext
    | just ρ | just ρ′ =
    cong-◂ (match-sound p t lp left (extends-left ρ ρ′ ext))
      (match-sound* ps ts lps right
        (extends-right ρ ρ′
          (λ x found found′ →
            apart x (bound-occur p t left found)
              (bound-occur* ps ts right found′))
          ext))
  match-sound* (p ◂ ps) (t ◂ ts) _ () ext | just _ | nothing
  match-sound* (p ◂ ps) (t ◂ ts) _ () ext | nothing | _

  -- A linear match of a well-typed application, including a constructor
  -- application, can reduce to the substituted right-hand side at the same
  -- sort.
  match-preserved : ∀ r → Legal r → ∀ {n} {Δ : Ctx n}
    {candidate A ρ} {σ : Subst (size r) n} →
    Linear (lhs r) → match (lhs r) candidate ≡ just ρ → Extends σ ρ →
    Δ ⊢ candidate ∶ A → Δ ⊢ sub σ (rhs r) ∶ A
  match-preserved r ok {candidate = candidate} {σ = σ} linear matched extends typed
    with match-sound (lhs r) candidate linear matched extends
  ... | refl = instance-preserved r ok σ typed

  -- Agda's runtime matcher requires a binding for every rule variable.
  -- A constructor parameter that is erased from the field list has no
  -- binding, so the field match cannot supply a complete substitution.
  record BoundAt {m n} (ρ : Partial m n) (x : Fin m) : Set where
    constructor bound-at
    field
      term : Term n
      evidence : ρ x ≡ just term

  Complete : ∀ {m n} → Partial m n → Set
  Complete ρ = ∀ x → BoundAt ρ x

  missing-parameter-blocks : ∀ {m n} (ρ : Partial m n) x →
    ρ x ≡ nothing → ¬ Complete ρ
  missing-parameter-blocks ρ x missing complete with complete x
  ... | bound-at u found = absent missing found
    where
    absent : ∀ {n} {a : Maybe (Term n)} {u : Term n} →
      a ≡ nothing → a ≡ just u → ⊥
    absent refl ()

------------------------------------------------------------------------
-- Natural literal heads

-- Model the fragment recognized by the fast reducer before matching rules.
-- A successor of a numeral compacts to a numeral, while a successor of a
-- symbolic operand keeps its constructor head.
module FastNaturals where
  data Written : Set where
    numeral : ℕ → Written
    zero-con operand : Written
    suc-con : Written → Written

  compact : Written → Maybe ℕ
  compact (numeral n) = just n
  compact zero-con = just 0
  compact operand = nothing
  compact (suc-con term) with compact term
  ... | just n = just (suc n)
  ... | nothing = nothing

  literal-head : Written → Bool
  literal-head (numeral _) = true
  literal-head zero-con = true
  literal-head operand = false
  literal-head (suc-con term) = literal-head term

  is-number : Maybe ℕ → Bool
  is-number (just _) = true
  is-number nothing = false

  literal-head-correct : ∀ term → is-number (compact term) ≡ literal-head term
  literal-head-correct (numeral _) = refl
  literal-head-correct zero-con = refl
  literal-head-correct operand = refl
  literal-head-correct (suc-con term) with compact term | literal-head-correct term
  ... | just _ | eq = eq
  ... | nothing | eq = eq

------------------------------------------------------------------------
-- Each condition is needed

-- Two sorts, 0 and 1, and four symbols: the constants c : 0 and d : 1,
-- g : 1 → 0, and k : 0 → 0.

arguments : Sym → List Ty
arguments 2 = 1 ∷ []
arguments 3 = 0 ∷ []
arguments _ = []

result : Sym → Ty
result 1 = 1
result _ = 0

module Conditions where
  open Signature arguments result
    using (Term; var; app; ε; _◂_; Ctx; _⊢_∶_; Rule; rule; _∈_; argument; first; later;
           Subst; sub)
  open Rule using (lhs; rhs)

  c d : ∀ {n} → Term n
  c = app 0 ε
  d = app 1 ε

  g k : ∀ {n} → Term n → Term n
  g t = app 2 (t ◂ ε)
  k t = app 3 (t ◂ ε)

  zero≢one : ¬ (0 ≡ 1)
  zero≢one ()

  -- Without the binding condition. The rule `k x ↦ g y` over `x : 0, y : 1`
  -- is well typed, but `y` does not occur on the left. Rewriting the
  -- well-typed `k c` with `y := c` gives `g c`, which has no sort.

  unbound-context : Ctx 2
  unbound-context zero = 0
  unbound-context (suc zero) = 1

  unbound : Rule
  unbound = rule 2 unbound-context 3 (var zero ◂ ε) (g (var (suc zero)))

  unbound-lhs : unbound-context ⊢ lhs unbound ∶ 0
  unbound-lhs = app refl (var zero ◂ ε)

  unbound-rhs : unbound-context ⊢ rhs unbound ∶ 0
  unbound-rhs = app refl (var (suc zero) ◂ ε)

  y-not-bound : ¬ (suc zero ∈ lhs unbound)
  y-not-bound (argument (first ()))
  y-not-bound (argument (later ()))

  no-context : Ctx 0
  no-context ()

  by-c : Subst 2 0
  by-c _ = c

  unbound-instance : no-context ⊢ sub by-c (lhs unbound) ∶ 0
  unbound-instance = app refl (app refl ε ◂ ε)

  unbound-result-untyped : ∀ {A} → ¬ (no-context ⊢ sub by-c (rhs unbound) ∶ A)
  unbound-result-untyped (app _ (app () ε ◂ ε))

  -- Without a symbol at the head. A rule `x ↦ c` over `x : 0` is well typed
  -- and binds its only variable, but its left-hand side matches every term:
  -- the instance `d`, of sort 1, would become `c`, of sort 0.

  variable-context : Ctx 1
  variable-context _ = 0

  variable-lhs : variable-context ⊢ var zero ∶ 0
  variable-lhs = var zero

  variable-rhs : variable-context ⊢ c ∶ 0
  variable-rhs = app refl ε

  by-d : Subst 1 0
  by-d _ = d

  variable-instance : no-context ⊢ sub by-d (var zero) ∶ 1
  variable-instance = app refl ε

  variable-result-untyped : ¬ (no-context ⊢ sub by-d c ∶ 1)
  variable-result-untyped (app () ε)

-- Without linearity. Matching the pattern `p x x` (with p : 0 → 0 → 0)
-- against `p c (k c)` unites the bindings `x := c` and `x := k c`; the
-- union keeps `x := c`, and the substitution that agrees with it turns
-- the pattern into `p c c`, which is not the term. Agda compares the two
-- bindings by conversion; agx refuses non-linear left-hand sides.

arguments₂ : Sym → List Ty
arguments₂ 4 = 0 ∷ 0 ∷ []
arguments₂ n = arguments n

module NonLinear where
  open Signature arguments₂ result
    using (Term; var; app; ε; _◂_; Subst; sub; Partial; union; single; none; match;
           Extends; Linear; here; first)

  c₂ : Term 0
  c₂ = app 0 ε

  k₂ : Term 0 → Term 0
  k₂ t = app 3 (t ◂ ε)

  pattern₂ : Term 1
  pattern₂ = app 4 (var zero ◂ var zero ◂ ε)

  term₂ : Term 0
  term₂ = app 4 (c₂ ◂ k₂ c₂ ◂ ε)

  everywhere-c : Subst 1 0
  everywhere-c _ = c₂

  found : Partial 1 0
  found = union (single zero c₂) (union (single zero (k₂ c₂)) none)

  matched : match pattern₂ term₂ ≡ just found
  matched = refl

  agrees : Extends everywhere-c found
  agrees zero refl = refl

  not-an-instance : ¬ (sub everywhere-c pattern₂ ≡ term₂)
  not-an-instance ()

  not-linear : ¬ Linear pattern₂
  not-linear (_ , (_ , apart)) = apart zero here (first here)
