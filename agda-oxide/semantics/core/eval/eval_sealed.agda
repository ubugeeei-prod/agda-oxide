{-# OPTIONS --safe --without-K #-}

module eval_sealed where

open import Agda.Builtin.Nat using (zero; suc; _+_; _-_) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import eval_bounds using (sym)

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

-- Observations made within one reduction share an immutable meaning for
-- each call. A failed or unfinished reduction supplies no saved result.
-- The concrete bounded argument walk must return equality only on an
-- exact match. Exhausting that walk always permits a miss.
module CompletedCalls (Call Result : Set) (run : Call → Maybe Result) where
  open import Agda.Builtin.List using (List; []; _∷_)

  data Entry : Set where
    saved : (key : Call) (v : Result) → run key ≡ just v → Entry

  module Lookup (match : (q key : Call) → Maybe (q ≡ key)) where
    lookup : Call → List Entry → Maybe Result
    lookup q [] = run q
    lookup q (saved key v _ ∷ rest) with match q key
    ... | just _ = just v
    ... | nothing = lookup q rest

    agrees : ∀ q entries → lookup q entries ≡ run q
    agrees q [] = refl
    agrees q (saved key v done ∷ rest) with match q key
    ... | just refl = sym done
    ... | nothing = agrees q rest

-- The evaluator collects the reverse of the argument list. Matching
-- unwinds the same recursion and consumes only application cells.
module RetainedSpine (Value : Set) where
  open import Agda.Builtin.List using (List; []; _∷_)

  data Step : Set where
    apply : Value → Step
    project : ℕ → Step

  build : List Value → List Step → List Step
  build [] tail = tail
  build (x ∷ rest) tail = build rest (apply x ∷ tail)

  -- Successful matches witness the exact suffix left over. A failed
  -- comparison, including reaching the size limit, supplies no witness.
  data Matches : ℕ → List Value → List Step → List Step → Set where
    done : ∀ {fuel spine} → Matches fuel [] spine spine
    pop : ∀ {fuel x rest spine tail} →
          Matches fuel rest spine (apply x ∷ tail) →
          Matches (suc fuel) (x ∷ rest) spine tail

  suffix : ∀ {fuel args spine tail} →
           Matches fuel args spine tail → spine ≡ build args tail
  suffix done = refl
  suffix (pop smaller) = suffix smaller

  reuse : ∀ {fuel args spine} →
          Matches fuel args spine [] → spine ≡ build args []
  reuse = suffix

  -- Resuming a neutral function reads every cell in reverse order.
  -- A projection cannot contribute an argument.
  arguments : List Step → List Value → Maybe (List Value)
  arguments [] acc = just acc
  arguments (apply x ∷ rest) acc = arguments rest (x ∷ acc)
  arguments (project i ∷ rest) acc = nothing

  rebuild : ∀ spine acc xs → arguments spine acc ≡ just xs →
            build xs [] ≡ build acc spine
  rebuild [] acc .acc refl = refl
  rebuild (apply x ∷ rest) acc xs ok = rebuild rest (x ∷ acc) xs ok
  rebuild (project i ∷ rest) acc xs ()

  resume : ∀ spine xs → arguments spine [] ≡ just xs → build xs [] ≡ spine
  resume spine xs = rebuild spine [] xs
