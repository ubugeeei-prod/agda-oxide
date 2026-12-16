{-# OPTIONS --safe --without-K #-}

module session where

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

open import session_context public using (module RefinedPair)
open import session_entities public using
  (Kind; defines; constructs; projects; shares; shared; shares-same; shares-sym)
open import session_state public using
  (_∈ᵇ_; declare; Unique; []; _∷_; ==-refl; declare-unique; declare-duplicate
  ; declare-fresh; ∈ᵇ-head; redeclare)
open import session_scope public using
  (_∨_; ¬ᵇ_; taken; admits; ∨-false; ∨-true; admits-free; admits-outside
  ; definition-refuses; definition-refused; admits-let; refuses-let)

------------------------------------------------------------------------
-- Sealed definitions across modules

-- `Session.reveal` makes the sealed definitions agree with the current
-- scope: it withholds every shown definition that the scope may not see
-- (`conceal`), then discloses every withheld one that it may see. A seal is
-- shown or withheld; `shows` is the scope's verdict on it. Whatever an
-- earlier module disclosed, and in whatever state a checked import's
-- definitions arrive, after `reveal` exactly what the scope may see is
-- shown. So a cached module's sealed definitions are sealed for an importer
-- whose scope does not see them.

module Disclosure (Id : Set) (shows : Id → Bool) where

  State : Set
  State = Id → Bool

  and : Bool → Bool → Bool
  and true b = b
  and false _ = false

  -- Conceal keeps a definition shown only where the scope sees it.
  conceal : State → State
  conceal shown i = and (shown i) (shows i)

  -- Disclose shows each withheld definition that the scope sees.
  either : Bool → Bool → Bool
  either true _ = true
  either false b = b

  disclose : State → State
  disclose shown i = either (shown i) (shows i)

  reveal : State → State
  reveal shown = disclose (conceal shown)

  reveal-exact : ∀ shown i → reveal shown i ≡ shows i
  reveal-exact shown i with shown i | shows i
  ... | true | true = refl
  ... | true | false = refl
  ... | false | true = refl
  ... | false | false = refl

  -- So the result depends on the scope alone.
  history-free : ∀ shown shown′ i → reveal shown i ≡ reveal shown′ i
  history-free shown shown′ i with reveal shown i | reveal-exact shown i
                                  | reveal shown′ i | reveal-exact shown′ i
  ... | _ | refl | _ | refl = refl

-- Who may see an abstract definition. Agda's `treatAbstractly'` shows it to
-- the abstract scope of its module and of the module's submodules, compared
-- with `isLeChildModuleOf` on module names. Names are compared by their
-- identities, so a submodule is one declared inside the module, in the same
-- file. A top-level module `M.Child` checked from another file is not a
-- submodule of `M`, though its dotted name extends `M`'s.
--
-- A module is a top-level unit and a path of nested module names in it.
-- `dotted` is the name that agx's `within` compares as text.

module AbstractScope where

  data Name : Set where
    named : ℕ → Name

  same : Name → Name → Bool
  same (named a) (named b) = a == b

  prefix : List Name → List Name → Bool
  prefix [] _ = true
  prefix (_ ∷ _) [] = false
  prefix (a ∷ as) (b ∷ bs) with same a b
  ... | true = prefix as bs
  ... | false = false

  record Module : Set where
    constructor module-at
    field
      unit : ℕ
      top : List Name
      path : List Name

  open Module using (unit; top; path)

  append : List Name → List Name → List Name
  append [] ys = ys
  append (x ∷ xs) ys = x ∷ append xs ys

  dotted : Module → List Name
  dotted m = append (top m) (path m)

  -- Agda: the same unit, and the owner's path a prefix of the current one.
  sees : (current owner : Module) → Bool
  sees current owner with unit current == unit owner
  ... | true = prefix (path owner) (path current)
  ... | false = false

  -- agx's `within` when decision 0544 was written: the dotted names alone.
  sees-by-text : (current owner : Module) → Bool
  sees-by-text current owner = prefix (dotted owner) (dotted current)

  -- An importer checked from another unit never sees an abstract body.
  importer-sealed : ∀ current owner → (unit current == unit owner) ≡ false →
                    sees current owner ≡ false
  importer-sealed current owner p with unit current == unit owner
  importer-sealed current owner () | true
  ... | false = refl

  -- Within one unit the dotted names decide it, as the top name is shared.
  prefix-append : ∀ xs ys zs → prefix (append xs ys) (append xs zs) ≡ prefix ys zs
  prefix-append [] ys zs = refl
  prefix-append (named a ∷ xs) ys zs with a == a | ==-refl a
  ... | true | refl = prefix-append xs ys zs

  same-unit : ∀ u t p q → sees (module-at u t p) (module-at u t q) ≡
                          sees-by-text (module-at u t p) (module-at u t q)
  same-unit u t p q with u == u | ==-refl u
  ... | true | refl = sym (prefix-append t q p)
    where
    sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
    sym refl = refl

  -- Across units the text is not enough: `Sealed` (unit 0) and the separate
  -- top-level module `Sealed.Child` (unit 1).
  sealed : Module
  sealed = module-at 0 (named 0 ∷ []) []

  child : Module
  child = module-at 1 (named 0 ∷ named 1 ∷ []) []

  child-by-text : sees-by-text child sealed ≡ true
  child-by-text = refl

  child-sealed : sees child sealed ≡ false
  child-sealed = refl

------------------------------------------------------------------------
-- The type of a neutral application

-- `Session.spine_type` reads only the final type of a head applied to a
-- spine. It keeps the arguments not yet applied to the head, newest first,
-- and applies them only when a projection needs the head. Applying them
-- then builds the head that applying each argument in turn would have.

module SpineHeads (Value : Set) (apply : Value → Value → Value) where

  eager : Value → List Value → Value
  eager head [] = head
  eager head (x ∷ xs) = eager (apply head x) xs

  pending : List Value → Value → Value
  pending [] head = head
  pending (x ∷ xs) head = apply (pending xs head) x

  deferred : List Value → Value → List Value → Value
  deferred later head [] = pending later head
  deferred later head (x ∷ xs) = deferred (x ∷ later) head xs

  deferred-eager : ∀ later head xs →
                   deferred later head xs ≡ eager (pending later head) xs
  deferred-eager later head [] = refl
  deferred-eager later head (x ∷ xs) = deferred-eager (x ∷ later) head xs

  deferred-applies : ∀ head xs → deferred [] head xs ≡ eager head xs
  deferred-applies head xs = deferred-eager [] head xs

-- With another argument to follow, `Session.codomain` builds the closure of
-- a syntactic function type's codomain directly. Instantiating the closure
-- would also evaluate the domain, which the next step ignores.

module SpineCodomains
  (Term Value Env : Set)
  (pi : Term → Term → Term)
  (extend : Value → Env → Env)
  (eval : Env → Term → Value)
  where

  record Closure : Set where
    constructor closure
    field
      env : Env
      body : Term

  data View : Set where
    function : Value → Closure → View
    other : View

  module Laws
    (view : Value → View)
    (eval-pi : ∀ env domain body →
               view (eval env (pi domain body)) ≡
               function (eval env domain) (closure env body))
    where

    instantiate : Closure → Value → Value
    instantiate (closure env body) argument = eval (extend argument env) body

    codomain : Env → Term → Value → Closure
    codomain env body argument = closure (extend argument env) body

    skips-domain : ∀ env domain body argument →
                   view (instantiate (closure env (pi domain body)) argument) ≡
                   function (eval (extend argument env) domain)
                            (codomain env body argument)
    skips-domain env domain body argument =
      eval-pi (extend argument env) domain body
